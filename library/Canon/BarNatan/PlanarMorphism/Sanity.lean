import Canon.BarNatan.PlanarMorphism
import Canon.Lemmas.BarNatan.DottedInvariance
import Canon.Lemmas.BarNatan.TangleAlgebra
import Canon.Lemmas.BarNatan.WiringAlgebra
import Canon.Lemmas.BarNatan.BracketOperation
import Canon.Lemmas.BarNatan.DottedFunctor
import Canon.BarNatan.TangleAlgebra.Sanity
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Tests for morphisms from the oriented tangles to a planar algebra

* The notion gives back morphisms of oriented planar algebras, whichever algebra of tangles and
  oriented form are used; the value at a tangle drawn by a composite diagram is the operation at
  the values of the pieces; the values at the tangles of the pieces determine the composite.
* Examples: the classes of the Khovanov complexes over dotted cobordisms; the map with value `1`
  to the products of natural numbers; composites with homomorphisms.
* Non-examples: the map with value `2` to the products, for the diagram without holes; the map
  with value `0` to the products, which commutes with every diagram that has a hole; the map with
  value `1` to the sums; the classes of the Khovanov complexes read after an exchange of the empty
  diagram and the circle, which commute with a planar algebra on the sets of tangles other than
  that of tangles.
-/

namespace BarNatan

namespace PlanarMorphismSanity

open CategoryTheory

universe u

variable {P : ℕ → Type u} {B : PlanarAlgebraB P} {Φ : ∀ s, OrientedTangle s → P s.length}

/-- For the algebra of oriented tangles and any oriented form of `B` these are the morphisms of
oriented planar algebras. -/
theorem isTangleMorphism_iff {C : OrientedPlanarAlgebra OrientedTangle}
    (hC : OrientedTangle.IsPlanarAlgebra C) {B' : OrientedPlanarAlgebra fun s => P s.length}
    (hB : B.IsOrientedForm B') : B.IsTangleMorphism Φ ↔ C.IsMorphism B' Φ := by
  refine ⟨?_, fun h => ⟨C, B', hC, hB, h⟩⟩
  rintro ⟨C₁, B₁, hC₁, hB₁, hm⟩ d ss s D x
  exact (congrArg (Φ s) (hC.op_eq hC₁ D x)).trans
    ((hm D x).trans ((hB₁ D _).trans (hB D _).symm))

/-- The value at the tangle of a composite diagram is the operation at the values of the
pieces. -/
theorem composite_eq (h : B.IsTangleMorphism Φ) {d : ℕ} {ss : Fin d → List Bool} {s : List Bool}
    (D : OrientedPlanarArcCode (Fin d) ss s) (T : ∀ i, OrientedTangleDiagram (ss i))
    {U : OrientedTangleDiagram s} (hU : D.IsActOriented T U) :
    Φ s (OrientedTangle.mk U) = B.op (OrientedPlanarArcDiagram.mk D).toPlanarArcDiagram
      fun i => Φ (ss i) (OrientedTangle.mk (T i)) := by
  obtain ⟨C, B', hC, hB, hm⟩ := h
  exact (congrArg (Φ s) (hC.op_mk hU).symm).trans ((hm _ _).trans (hB _ _))

/-- If two families of tangles have the same values then so have their composites. -/
theorem composite_congr (h : B.IsTangleMorphism Φ) {d : ℕ} {ss : Fin d → List Bool}
    {s : List Bool} (D : OrientedPlanarArcCode (Fin d) ss s)
    (T T' : ∀ i, OrientedTangleDiagram (ss i)) {U U' : OrientedTangleDiagram s}
    (hU : D.IsActOriented T U) (hU' : D.IsActOriented T' U')
    (e : ∀ i, Φ (ss i) (OrientedTangle.mk (T i)) = Φ (ss i) (OrientedTangle.mk (T' i))) :
    Φ s (OrientedTangle.mk U) = Φ s (OrientedTangle.mk U') :=
  (composite_eq h D T hU).trans
    ((congrArg (B.op _) (funext e)).trans (composite_eq h D T' hU').symm)

/-! ### Examples -/

/-- In a commutative monoid, the product of the inputs is an operation for every planar arc
diagram, and these operations form a planar algebra. -/
def prodAlgebra (M : Type) [CommMonoid M] : PlanarAlgebraB fun _ => M where
  op _ x := ∏ i, x i
  op_radial _ _ _ x := Fintype.prod_unique _
  op_subst _ _ _ _ _ _ x := by
    rw [← Fintype.prod_sigma']
    exact Fintype.prod_equiv finSigmaFinEquiv.symm _ _ fun _ => rfl

/-- In an additive commutative monoid, the sum of the inputs is an operation for every planar arc
diagram, and these operations form a planar algebra. -/
def sumAlgebra (M : Type) [AddCommMonoid M] : PlanarAlgebraB fun _ => M where
  op _ x := ∑ i, x i
  op_radial _ _ _ x := Fintype.sum_unique _
  op_subst _ _ _ _ _ _ x := by
    rw [← Fintype.sum_sigma']
    exact Fintype.sum_equiv finSigmaFinEquiv.symm _ _ fun _ => rfl

/-- The classes of the Khovanov complexes over dotted cobordisms, with their gradings, give a
morphism from the tangles. -/
theorem exists_isTangleMorphism_dottedKhovanovComplex (R : Type) [CommRing R] :
    ∃ (B : PlanarAlgebraB fun k =>
        Quotient (isIsomorphicSetoid (KomH (Mat_ (ShiftedDotted R k)))))
      (Φ : ∀ s, OrientedTangle s →
        Quotient (isIsomorphicSetoid (KomH (Mat_ (ShiftedDotted R s.length))))),
      (∀ (s : List Bool) (T : OrientedTangleDiagram s) (lo : LinearOrder T.Crossing)
        (so : LinearOrder T.State),
        Φ s (OrientedTangle.mk T) = Quotient.mk _ ⟨dottedKhovanovComplex R T lo so⟩) ∧
      B.IsTangleMorphism Φ := by
  obtain ⟨B, Φ, C, B', _, hΦ, h⟩ := exists_planarAlgebra_morphism_dottedKhovanovComplex R
  exact ⟨B, Φ, hΦ, C, B', h⟩

/-- The map with value `1` is a morphism to the products of natural numbers. -/
theorem one_isTangleMorphism :
    (prodAlgebra ℕ).IsTangleMorphism fun _ _ => 1 :=
  ⟨OrientedTangle.planarAlgebra, (prodAlgebra ℕ).toOriented,
    OrientedTangle.isPlanarAlgebra_planarAlgebra,
    fun _ _ => rfl, fun {d _ _} _ _ =>
      (Finset.prod_const_one (s := (Finset.univ : Finset (Fin d))) (M := ℕ)).symm⟩

/-- A homomorphism after a morphism to products is a morphism. -/
theorem comp_monoidHom {M N : Type} [CommMonoid M] [CommMonoid N] (f : M →* N)
    {Φ : ∀ s, OrientedTangle s → M}
    (h : (prodAlgebra M).IsTangleMorphism Φ) :
    (prodAlgebra N).IsTangleMorphism fun s x => f (Φ s x) := by
  obtain ⟨C, B', hC, hB, hm⟩ := h
  exact ⟨C, (prodAlgebra N).toOriented, hC,
    fun _ _ => rfl, fun D x => (congrArg f ((hm D x).trans (hB D _))).trans
      (map_prod f (fun i => Φ _ (x i)) Finset.univ)⟩

/-! ### Non-examples -/

/-- The disk without holes, without marked points and without arcs, as an oriented diagram. -/
def emptyDisk : OrientedPlanarArcCode (Fin 0) (fun i => i.elim0) [] :=
  .mk (.mk { pair := Sum.map id id, loops := 0,
             pair_ne := by rintro (q | y); exacts [q.elim0, y.1.elim0] } 1
        (Sum.elim Fin.elim0 fun y => y.1.elim0) (fun _ => 0) Fin.elim0)
    Fin.elim0 (fun l => l.elim0) (by rintro (q | ⟨i, -⟩); exacts [q.elim0, i.elim0])

/-- The map with value `2` is no morphism to the products: the disk without holes gives `1`. -/
theorem two_not_isTangleMorphism :
    ¬ (prodAlgebra ℕ).IsTangleMorphism fun _ _ => 2 := by
  rintro ⟨C, B', -, hB, hm⟩
  have h := (hm (OrientedPlanarArcDiagram.mk emptyDisk) fun i => i.elim0).trans (hB _ _)
  have h' : (2 : ℕ) = 1 := h
  omega

/-- The map with value `0` is no morphism to the products, although it commutes with every
diagram that has a hole. -/
theorem zero_not_isTangleMorphism :
    ¬ (prodAlgebra ℕ).IsTangleMorphism fun _ _ => 0 := by
  rintro ⟨C, B', -, hB, hm⟩
  have h := (hm (OrientedPlanarArcDiagram.mk emptyDisk) fun i => i.elim0).trans (hB _ _)
  have h' : (0 : ℕ) = 1 := h
  omega

/-- The target matters: the map with value `1` is no morphism to the sums. -/
theorem one_not_isTangleMorphism_sum :
    ¬ (sumAlgebra ℕ).IsTangleMorphism fun _ _ => 1 := by
  rintro ⟨C, B', -, hB, hm⟩
  have h := (hm (OrientedPlanarArcDiagram.mk emptyDisk) fun i => i.elim0).trans (hB _ _)
  have h' : (1 : ℕ) = 0 := h
  omega

section Relabelling

open TangleAlgebraSanity (void ring swapClosed)

/-- A homotopy equivalence of formal complexes over dotted cobordisms that live on one shifted
smoothing without ends in degree `0` gives as many states to both smoothings. -/
theorem card_state_eq {T T' : OrientedTangleDiagram []} (hT : T.numCrossings = 0)
    (hT' : T'.numCrossings = 0) (lo : LinearOrder T.Crossing) (so : LinearOrder T.State)
    (lo' : LinearOrder T'.Crossing) (so' : LinearOrder T'.State)
    (e : HomotopyEquiv (dottedKhovanovComplex ℚ T lo so).obj
      (dottedKhovanovComplex ℚ T' lo' so').obj)
    (t : T.State) (t' : T'.State) :
    Fintype.card (Finset (T.smoothing t).Loop) = Fintype.card (Finset (T'.smoothing t').Loop) := by
  let K := (dottedKhovanovComplex ℚ T lo so).obj
  let L := (dottedKhovanovComplex ℚ T' lo' so').obj
  have hsub : ∀ {U : OrientedTangleDiagram []}, U.numCrossings = 0 →
      ∀ x y : U.State, x = y := fun hU x y => funext fun i => (Fin.cast hU i).elim0
  have hneg : ∀ {U : OrientedTangleDiagram []}, U.numCrossings = 0 → U.numNegative = 0 :=
    fun {U} hU => by
      have h0 : U.numNegative ≤ Fintype.card U.Crossing := Finset.card_le_univ _
      simpa [hU] using h0
  have hcard : ∀ {U : OrientedTangleDiagram []}, U.numCrossings = 0 → ∀ r : ℤ,
      (cubeLayer U.Crossing U.numNegative r).card = if r = 0 then 1 else 0 := fun {U} hU r => by
    have hh : ∀ x : U.State, (cubeHeight x : ℤ) = 0 := fun x => by
      have := cubeHeight_le x
      simp only [Fintype.card_fin, hU] at this
      omega
    split_ifs with hr
    · rw [Finset.card_eq_one]
      refine ⟨fun _ => false, Finset.eq_singleton_iff_unique_mem.2 ⟨?_, fun x _ => hsub hU _ _⟩⟩
      simp [cubeLayer, hh, hneg hU, hr]
    · rw [Finset.card_eq_zero, cubeLayer, Finset.filter_eq_empty_iff]
      intro x _
      rw [hh x, hneg hU]
      omega
  have hz : ∀ r : ℤ, r ≠ 0 → Limits.IsZero (K.X r) := fun r hr =>
    @isZero_of_isEmpty (ShiftedDotted ℚ 0) _ _ _
      (show IsEmpty (Fin (cubeLayer T.Crossing T.numNegative r).card) by
        rw [hcard hT r, if_neg hr]; infer_instance)
  have hz' : ∀ r : ℤ, r ≠ 0 → Limits.IsZero (L.X r) := fun r hr =>
    @isZero_of_isEmpty (ShiftedDotted ℚ 0) _ _ _
      (show IsEmpty (Fin (cubeLayer T'.Crossing T'.numNegative r).card) by
        rw [hcard hT' r, if_neg hr]; infer_instance)
  have hI : e.hom.f 0 ≫ e.inv.f 0 = 𝟙 (K.X 0) := by
    have := e.homotopyHomInvId.comm 0
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel 0 1 from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl),
      (hz 1 (by decide)).eq_of_tgt (K.d 0 1) 0,
      (hz (-1) (by decide)).eq_of_src (K.d (-1) 0) 0] at this
    simpa using this
  have hI' : e.inv.f 0 ≫ e.hom.f 0 = 𝟙 (L.X 0) := by
    have := e.homotopyInvHomId.comm 0
    rw [dNext_eq _ (show (ComplexShape.up ℤ).Rel 0 1 from rfl),
      prevD_eq _ (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl),
      (hz' 1 (by decide)).eq_of_tgt (L.d 0 1) 0,
      (hz' (-1) (by decide)).eq_of_src (L.d (-1) 0) 0] at this
    simpa using this
  have : Subsingleton (K.X 0).ι := show Subsingleton (Fin _) by
    rw [hcard hT 0, if_pos rfl]; infer_instance
  have : Subsingleton (L.X 0).ι := show Subsingleton (Fin _) by
    rw [hcard hT' 0, if_pos rfl]; infer_instance
  let a : (K.X 0).ι := ⟨0, by rw [hcard hT 0]; decide⟩
  let b : (L.X 0).ι := ⟨0, by rw [hcard hT' 0]; decide⟩
  let f := e.hom.f 0 a b
  let g := e.inv.f 0 b a
  have hfg : f ≫ g = 𝟙 _ := by
    have h := congrFun (congrFun hI a) a
    rw [Mat_.comp_apply, Mat_.id_apply_self, Fintype.sum_subsingleton _ b] at h
    exact h
  have hgf : g ≫ f = 𝟙 _ := by
    have h := congrFun (congrFun hI' b) b
    rw [Mat_.comp_apply, Mat_.id_apply_self, Fintype.sum_subsingleton _ a] at h
    exact h
  let i : (K.X 0).X a ≅ (L.X 0).X b := ⟨f, g, hfg, hgf⟩
  let l := (((ShiftedDotted.forget ℚ 0) ⋙ dottedFunctor ℚ).mapIso i).toLinearEquiv
  have hr : Fintype.card (Finset (T.smoothing (cubeVertex so T.numNegative 0 a)).Loop) =
      Fintype.card (Finset (T'.smoothing (cubeVertex so' T'.numNegative 0 b)).Loop) := by
    exact (Module.finrank_fintype_fun_eq_card ℚ).symm.trans
      (l.finrank_eq.trans (Module.finrank_fintype_fun_eq_card ℚ))
  rwa [hsub hT (cubeVertex so T.numNegative 0 a) t,
    hsub hT' (cubeVertex so' T'.numNegative 0 b) t'] at hr

/-- The exchange of the empty diagram and the circle takes the morphism of the classes of the
Khovanov complexes to a map that is no morphism: the sets of tangles carry other planar algebras,
but only that of tangles counts. -/
theorem exists_not_isTangleMorphism_comp_equiv :
    ∃ (P : ℕ → Type 1) (B : PlanarAlgebraB P) (Φ : ∀ s, OrientedTangle s → P s.length)
      (e : ∀ s, OrientedTangle s ≃ OrientedTangle s),
      B.IsTangleMorphism Φ ∧ ¬ B.IsTangleMorphism fun s x => Φ s (e s x) := by
  classical
  obtain ⟨B, Φ, hΦ, h⟩ := exists_isTangleMorphism_dottedKhovanovComplex ℚ
  let e := swapClosed (OrientedTangle.mk void) (OrientedTangle.mk (ring true))
  refine ⟨_, B, Φ, e, h, fun h' => ?_⟩
  obtain ⟨U, hU, hiso⟩ := TangleAlgebraSanity.placed_empty
  have hU' : OrientedTangle.mk U = OrientedTangle.mk void :=
    OrientedTangle.mk_eq_of_iso hiso
  have h1 := composite_eq h TangleAlgebraSanity.empty (fun i => i.elim0) hU
  have h2 := composite_eq h' TangleAlgebraSanity.empty (fun i => i.elim0) hU
  rw [hU'] at h1 h2
  have h3 : Φ [] (OrientedTangle.mk (ring true)) = Φ [] (OrientedTangle.mk void) := by
    have hsw : e [] (OrientedTangle.mk void) = OrientedTangle.mk (ring true) :=
      Equiv.swap_apply_left _ _
    rw [← hsw]
    exact h2.trans ((congrArg (B.op _) (funext fun i => i.elim0)).trans h1.symm)
  let lo : LinearOrder (ring true).Crossing := inferInstanceAs (LinearOrder (Fin 0))
  let so : LinearOrder (ring true).State := LinearOrder.lift' (fun _ => ()) fun x y _ =>
    funext fun i => i.elim0
  let lo' : LinearOrder void.Crossing := inferInstanceAs (LinearOrder (Fin 0))
  let so' : LinearOrder void.State := LinearOrder.lift' (fun _ => ()) fun x y _ =>
    funext fun i => i.elim0
  rw [hΦ [] (ring true) lo so, hΦ [] void lo' so'] at h3
  obtain ⟨d⟩ := (KomH.nonempty_iso_iff _ _).1 (Quotient.exact h3)
  have hc := card_state_eq rfl rfl lo so lo' so' d (fun i => i.elim0) (fun i => i.elim0)
  revert hc
  decide

end Relabelling

end PlanarMorphismSanity

end BarNatan
