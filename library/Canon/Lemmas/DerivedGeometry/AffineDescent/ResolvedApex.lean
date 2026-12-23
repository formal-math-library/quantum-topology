import Canon.Lemmas.DerivedGeometry.AffineDescent.ApexDiagram
import Canon.Lemmas.DerivedGeometry.DGModule.HeartObjects
import Canon.Lemmas.DerivedGeometry.EtaleLift.ToAnimatedPiZero
import Canon.Lemmas.InfinityCat.AbelianCones.AugmentedTotalization

/-!
# An algebra that resolves the algebra of cones has the homology of the cones

Let a coherent diagram of semifree algebras on the simplices with an initial object adjoined have
at that object an algebra that maps onto the connective algebra of cones on the simplices, with
acyclic kernel, through the chains from the apex.  If the homology of the vertices is exact in
positive degrees, the cycle cones of negative degree are boundaries, so the algebra at the apex
maps to the cones of its elements by a quasi-isomorphism.

## Main results

* `DerivedGeometry.unitDiagram.IsConeResolution.isQuasiIsoAtVertices`.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory InfinityCat CoherentNerve

namespace DerivedGeometry.unitDiagram

variable {k : Type u} [CommRing k] {R : Type (u + 1)} [Category.{u + 1} R]
  {c : nerve R ⟶ DGAlgebra k} {P : Type u} [Category.{u} P] {v : WithInitial P ⥤ R}

/-- The element of the algebra at the apex given by a vertex of its elements. -/
noncomputable def vertexPoint (c : nerve R ⟶ DGAlgebra k) (v : WithInitial P ⥤ R) {e : ℤ}
    (x : (((unitDiagram c v).elements e).obj .star).obj (op ⦋0⦌)) :
    (algebra c v .star).1.obj.carrier :=
  (pointValue (algebra c v .star).1).hom.toAlgHom (coefficient _ x)

/-- The constants at the element of a vertex are its coefficient. -/
theorem constants_vertexPoint {e : ℤ}
    (x : (((unitDiagram c v).elements e).obj .star).obj (op ⦋0⦌)) :
    (constants (algebra c v .star).1 (op ⦋0⦌)).hom.toAlgHom (vertexPoint c v x) =
      coefficient _ x :=
  congrArg (fun f => f.hom.toAlgHom (coefficient _ x))
    (pointValue_comp_constants (algebra c v .star).1)

/-- The element of a vertex has the degree of the vertex. -/
theorem vertexPoint_mem {e : ℤ} (x : (((unitDiagram c v).elements e).obj .star).obj (op ⦋0⦌)) :
    vertexPoint c v x ∈ (algebra c v .star).1.obj.deg e :=
  (pointValue (algebra c v .star).1).hom.map_mem (coefficient_mem x)

/-- Every element of the algebra at the apex of one degree is that of a vertex. -/
theorem exists_vertexPoint_eq {e : ℤ} {r : (algebra c v .star).1.obj.carrier}
    (hr : r ∈ (algebra c v .star).1.obj.deg e) :
    ∃ x : (((unitDiagram c v).elements e).obj .star).obj (op ⦋0⦌), vertexPoint c v x = r := by
  obtain ⟨x, hx⟩ := exists_coefficient_eq (c := c) (w := v) (p := .star) (d := op ⦋0⦌)
    ((constants (algebra c v .star).1 (op ⦋0⦌)).hom.map_mem hr)
  exact ⟨x, (congrArg (pointValue _).hom.toAlgHom hx).trans
    (congrArg (fun f => f.hom.toAlgHom r) (constants_comp_pointValue (algebra c v .star).1))⟩

/-- The element of the differential is the differential of the element. -/
theorem vertexPoint_differential {e e' : ℤ} (h : e' + 1 = e)
    (x : (((unitDiagram c v).elements e).obj .star).obj (op ⦋0⦌)) :
    vertexPoint c v ((((unitDiagram c v).differential e e').app .star).app _ x) =
      (algebra c v .star).1.obj.d (vertexPoint c v x) :=
  (congrArg (pointValue (algebra c v .star).1).hom.toAlgHom (coefficient_differential h x)).trans
    ((pointValue (algebra c v .star).1).hom.map_d _)

/-- A vertex is known from its element. -/
theorem vertexPoint_injective {e : ℤ} : Function.Injective
    (vertexPoint c v : (((unitDiagram c v).elements e).obj .star).obj (op ⦋0⦌) → _) := fun x y h =>
  coefficient_injective ((constants_vertexPoint x).symm.trans
    ((congrArg _ h).trans (constants_vertexPoint y)))

/-- The cones on the chains are the cone families of the restricted diagram. -/
theorem mem_coneDegrees_iff {m : ℤ}
    {z : ∀ i : PointConeIndex (P := P), (coneLevel c (WithInitial.incl ⋙ v) i).obj.carrier} :
    z ∈ (coneDegrees c (WithInitial.incl ⋙ v)).deg m ↔
      ∃ h : (((unitDiagram c v).complex.comap WithInitial.incl).obj m).cones
        (⊤ : (nerve P).Subcomplex) (SSet.stdSimplex.obj ⦋0⦌ : SSet.{u}),
          ∀ i : PointConeIndex (P := P), coefficient (c := c) (w := v)
            (p := WithInitial.of ((i.σ.1 : ComposableArrows P i.n).obj i.j.down)) i.d
              (h.1 i.n i.σ i.j i.d i.b i.s) = z i := by
  with_unfolding_all rfl

variable {q : (algebra c v .star).1 ⟶ coneAlgebra c (WithInitial.incl ⋙ v)}

/-- Through the chains from the apex a vertex gives the family of its element. -/
theorem coefficient_apexConeApp
    (hq : ∀ {n : ℕ} (σ : ComposableArrows P n) (j : Level.{u} n) (d : SimplexCategoryᵒᵖ)
      (s : (Chains (CoherentNerve.apex n) (aboveApex n j)).obj d),
      (⟨_, _, ((show EnrichedFunctor SSet.{u} (SimplicialThickening (Level.{u} (n + 1)))
          (semifreeAlgebras k).Obj from c.app (op ⦋n + 1⦌) (apexChain σ ⋙ v)).map
            ⟨CoherentNerve.apex n⟩ ⟨aboveApex n j⟩).app d s⟩ :
        Σ X Y : (semifreeAlgebras k).Obj, (sHom X Y).obj d) =
          ⟨algebra c v .star, algebra c (WithInitial.incl ⋙ v) (σ.obj j.down),
            (mapsUnderFormsEquiv (algebra c v .star).1
              (algebra c (WithInitial.incl ⋙ v) (σ.obj j.down)).1 d).symm
              (q ≫ (coneDegrees c (WithInitial.incl ⋙ v)).connective.eval
                ⟨n, ⟨σ, trivial⟩, j, d, pointSimplex d, s⟩)⟩)
    {e : ℤ} (x : (((unitDiagram c v).elements e).obj .star).obj (op ⦋0⦌))
    (i : PointConeIndex (P := P)) :
    coefficient (c := c) (w := v)
      (p := WithInitial.of ((i.σ.1 : ComposableArrows P i.n).obj i.j.down)) i.d
        ((((unitDiagram c v).complex.obj e).apexConeApp (op ⦋0⦌) x).1
          i.n i.σ i.j i.d i.b i.s) =
      (q.hom.toAlgHom (vertexPoint c v x)).1 i := by
  obtain ⟨n, ⟨σ, _⟩, j, d, b, s⟩ := i
  rw [eq_pointSimplex b]
  have ha : arrow (c := c) (w := v) (apexChain σ) (CoherentNerve.apex n) (aboveApex n j) s =
      (mapsUnderFormsEquiv (algebra c v .star).1
        (algebra c (WithInitial.incl ⋙ v) (σ.obj j.down)).1 d).symm
          (q ≫ (coneDegrees c (WithInitial.incl ⋙ v)).connective.eval
            ⟨n, ⟨σ, trivial⟩, j, d, pointSimplex d, s⟩) :=
    eq_of_sigma_eq ((mk_sCast _ _ _).trans (hq σ j d s))
  refine (coefficient_act (c := c) (w := v) (apexChain σ) (CoherentNerve.apex n) (aboveApex n j)
    s _).trans ?_
  rw [← arrow_app (c := c) (w := v) (apexChain σ) (CoherentNerve.apex n) (aboveApex n j) d s, ha]
  refine Eq.trans ?_ (congrArg (fun f => f.hom.toAlgHom (vertexPoint c v x))
    ((mapsUnderFormsEquiv (algebra c v .star).1
      (algebra c (WithInitial.incl ⋙ v) (σ.obj j.down)).1 d).apply_symm_apply
        (q ≫ (coneDegrees c (WithInitial.incl ⋙ v)).connective.eval
          ⟨n, ⟨σ, trivial⟩, j, d, pointSimplex d, s⟩)))
  have hx : coefficient d ((((unitDiagram c v).elements e).obj .star).map
      (SSet.stdSimplex.objEquiv.{u} (pointSimplex.{u} d)).op x) =
        (constants (algebra c v .star).1 d).hom.toAlgHom (vertexPoint c v x) := by
    refine (coefficient_map _ x).trans ?_
    rw [← constants_vertexPoint x]
    exact congrArg (fun f : (algebra c v .star).1 ⟶ level c v .star d =>
        f.hom.toAlgHom (vertexPoint c v x))
      (constants_map (R := (algebra c v .star).1) (SSet.stdSimplex.objEquiv.{u} (pointSimplex d)).op)
  exact congrArg _ hx

/-- A vertex of negative degree at any object is zero. -/
theorem coefficient_eq_zero_of_neg {p : WithInitial P} {e : ℤ} (he : e < 0)
    (x : (((unitDiagram c v).elements e).obj p).obj (op ⦋0⦌)) : coefficient (op ⦋0⦌) x = 0 := by
  have h : (pointValue (algebra c v p).1).hom.toAlgHom (coefficient (op ⦋0⦌) x) = 0 :=
    (Submodule.mem_bot k).1 ((algebra c v p).2.deg_eq_bot e he ▸
      (pointValue (algebra c v p).1).hom.map_mem (coefficient_mem x))
  refine (congrArg (fun f => f.hom.toAlgHom (coefficient (op ⦋0⦌) x))
    (pointValue_comp_constants (algebra c v p).1)).symm.trans ?_
  exact (congrArg (constants (algebra c v p).1 (op ⦋0⦌)).hom.toAlgHom h).trans (map_zero _)

/-- The values of a cone on the chains form a family. -/
theorem exists_mem_coneDegrees {e : ℤ}
    (h : (((unitDiagram c v).complex.comap WithInitial.incl).obj e).cones
      (⊤ : (nerve P).Subcomplex) (SSet.stdSimplex.obj ⦋0⦌ : SSet.{u})) :
    ∃ z ∈ (coneDegrees c (WithInitial.incl ⋙ v)).deg e, ∀ i : PointConeIndex (P := P),
      coefficient (c := c) (w := v)
        (p := WithInitial.of ((i.σ.1 : ComposableArrows P i.n).obj i.j.down)) i.d
          (h.1 i.n i.σ i.j i.d i.b i.s) = z i := by
  have hz := mem_coneDegrees_iff.2 ⟨h, fun i => Eq.refl
    (coefficient (c := c) (w := v)
      (p := WithInitial.of ((i.σ.1 : ComposableArrows P i.n).obj i.j.down)) i.d
        (h.1 i.n i.σ i.j i.d i.b i.s))⟩
  exact ⟨_, hz, fun _ => rfl⟩

variable [Algebra ℚ k] {v : WithInitial SmallSimplex.{u} ⥤ R}

/-- **An algebra that resolves the connective algebra of cones has their homology.** -/
theorem IsConeResolution.isQuasiIsoAtVertices
    (hres : IsConeResolution c (WithInitial.incl ⋙ v) (algebra c v .star)
      (fun {n} σ => c.app (op ⦋n + 1⦌) (apexChain σ ⋙ v)))
    (hex : ((unitDiagram c v).complex.comap WithInitial.incl).HasExactVertexHomology) :
    IsQuasiIsoAtVertices (unitDiagram c v).complex.apexConeMap := by
  obtain ⟨q, hsurj, hker, hq⟩ := hres
  let C := (algebra c v .star).1
  refine { injective := ?_, surjective := ?_ }
  · rintro _ e rfl z y hz hzy
    rcases lt_or_ge e 0 with he | he
    · refine ⟨0, (map_zero _).trans (coefficient_injective ?_).symm⟩
      exact (coefficient_eq_zero_of_neg he z).trans (map_zero _).symm
    obtain ⟨Y, hY, hYy⟩ := exists_mem_coneDegrees y
    obtain ⟨yy, hyy, hyv⟩ := (coneDegrees c (WithInitial.incl ⋙ v)).connective.exists_mem_deg
      (m := e + 1) (x := Y) ⟨hY, fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
    let r := vertexPoint c v z
    have hr : C.obj.d r = 0 :=
      ((vertexPoint_differential (sub_add_cancel e 1) z).symm.trans
        (congrArg (vertexPoint c v) (hz (e - 1)))).trans
          ((congrArg _ (map_zero _)).trans (map_zero _))
    obtain ⟨x, hx, hqx⟩ := hsurj _ yy hyy
    have hdx : C.obj.d x ∈ C.obj.deg e := add_sub_cancel_right e 1 ▸ C.obj.d_mem hx
    have hqr : q.hom.toAlgHom r = (coneAlgebra c (WithInitial.incl ⋙ v)).obj.d yy := by
      refine Subtype.ext (funext fun i => ?_)
      refine (coefficient_apexConeApp hq z i).symm.trans ?_
      refine (congrArg (fun h : (((unitDiagram c v).complex.comap WithInitial.incl).obj e).cones
        (⊤ : (nerve SmallSimplex.{u}).Subcomplex) (SSet.stdSimplex.obj ⦋0⦌ : SSet.{u}) =>
          coefficient (c := c) (w := v)
            (p := WithInitial.of ((i.σ.1 : ComposableArrows SmallSimplex.{u} i.n).obj i.j.down))
            i.d (h.1 i.n i.σ i.j i.d i.b i.s)) hzy).trans ?_
      refine (coefficient_differential rfl _).trans ?_
      exact congrArg _ ((hYy i).trans (hyv i).symm)
    obtain ⟨w, hw, -, hdw⟩ := hker e (r - C.obj.d x) (sub_mem (vertexPoint_mem z) hdx)
      (by rw [map_sub, q.hom.map_d, hqx, hqr, sub_self])
      (by rw [map_sub, hr, C.obj.d_d, sub_zero])
    obtain ⟨w', hw'⟩ := exists_vertexPoint_eq (add_mem hx hw)
    refine ⟨w', vertexPoint_injective ((vertexPoint_differential rfl w').trans ?_)⟩
    rw [hw', map_add, hdw, add_sub_cancel]
  · rintro _ e rfl z' hz'
    rcases lt_or_ge e 0 with he | he
    · obtain ⟨c', hc'⟩ := AbComplex.exists_primitive_of_vertexValue_zero
        (V := (unitDiagram c v).complex.comap WithInitial.incl)
        (fun p => (unitDiagram c v).isFillable_valueComplex (.of p)) hex e z' hz' 0
        ((map_zero _).trans (coefficient_injective
          ((coefficient_eq_zero_of_neg he _).trans (map_zero _).symm)).symm)
      refine ⟨0, fun _ => map_zero _, c', hc'.trans ?_⟩
      exact ((congrArg _ (map_zero _)).trans (sub_zero z')).symm
    obtain ⟨Z, hZ, hZz⟩ := exists_mem_coneDegrees z'
    have hdZ : ∀ i, (coneLevel c (WithInitial.incl ⋙ v) i).obj.d (Z i) = 0 := fun i => by
      rw [← hZz i]
      refine (coefficient_differential (sub_add_cancel e 1) _).symm.trans ?_
      exact (congrArg _ (AbComplex.app_val_eq_zero hz' (e - 1) i.σ i.j i.b i.s)).trans (map_zero _)
    obtain ⟨zz, hzz, hzv⟩ := (coneDegrees c (WithInitial.incl ⋙ v)).connective.exists_mem_deg
      (m := e) (x := Z) ⟨hZ, fun h => absurd h (by omega), fun _ => hdZ⟩
    have hdz : (coneAlgebra c (WithInitial.incl ⋙ v)).obj.d zz = 0 :=
      Subtype.ext (funext fun i => (congrArg _ (hzv i)).trans (hdZ i))
    obtain ⟨x, hx, hqx⟩ := hsurj _ zz hzz
    obtain ⟨w, hw, hqw, hdw⟩ := hker (e - 1) (C.obj.d x) (C.obj.d_mem hx)
      (by rw [q.hom.map_d, hqx, hdz]) (C.obj.d_d x)
    obtain ⟨z, hz⟩ := exists_vertexPoint_eq (sub_mem hx (sub_add_cancel e 1 ▸ hw))
    refine ⟨z, fun e'' => ?_, 0, (map_zero _).trans (Eq.symm (sub_eq_zero.2 ?_))⟩
    · by_cases h : e'' + 1 = e
      · refine vertexPoint_injective ((vertexPoint_differential h z).trans ?_)
        rw [hz, map_sub, hdw, sub_self]
        exact ((congrArg _ (map_zero _)).trans (map_zero _)).symm
      · exact ConcreteCategory.congr_hom
          (NatTrans.congr_app ((unitDiagram c v).complex.shape e e'' h _) _) z
    · refine AbDiagram.cones.ext_val fun n σ j d b s => coefficient_injective (c := c) (w := v)
        (p := WithInitial.of ((σ.1 : ComposableArrows SmallSimplex.{u} n).obj j.down)) ?_
      refine ((hZz ⟨n, σ, j, d, b, s⟩).trans ?_).trans
        (coefficient_apexConeApp hq z ⟨n, σ, j, d, b, s⟩).symm
      rw [hz, map_sub, hqw, sub_zero, hqx]
      exact (hzv _).symm

end DerivedGeometry.unitDiagram
