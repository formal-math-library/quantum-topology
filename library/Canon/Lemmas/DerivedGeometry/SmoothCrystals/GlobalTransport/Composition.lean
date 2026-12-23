import Canon.Lemmas.DerivedGeometry.SmoothCrystals.GlobalTransport.Complex

/-!
# Transport and composition with multilinear maps on the source

Transporting the inner maps of a composite transports the composite: if `v j` are multilinear
maps over `h` out of complexes of D-modules and `g` is infinitesimally close to `h`, then the
composite of their transports with a map over `q` is the transport of the composite along `q ≫ g`.

## Main results

* `ComplexMultilinearMap.res_app_sum_smul`: values on combinations of sections.
* `DerivedGeometry.SmoothCrystals.comp_transportComplex`: the statement.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme (GradedSection DegreeMultilinearMap ComplexMultilinearMap)
open AlgebraicGeometry.Scheme.Modules (res res_res res_smul)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace AlgebraicGeometry.Scheme.ComplexMultilinearMap

variable {S T : Scheme.{u}} {q : T ⟶ S} {κ : Type} [Fintype κ] [LinearOrder κ]
  {M : κ → CochainComplex S.Modules ℤ} {N : CochainComplex T.Modules ℤ}

/-- The value of a multilinear map on combinations of sections, over an open of the source. -/
theorem res_app_sum_smul (χ : ComplexMultilinearMap q M N) {V : S.Opens} {W : T.Opens}
    (hW : W ≤ q ⁻¹ᵁ V) (d : κ → ℤ) {υ : κ → Type} [∀ j, Fintype (υ j)]
    (c : ∀ j, υ j → Γ(S, V)) (w : ∀ j, υ j → Γ((M j).X (d j), V)) (n : ℤ) :
    (N.X n).res hW (χ.app V (fun j => ⟨d j, ∑ i, c j i • w j i⟩) n) =
      ∑ i : ∀ j, υ j, (∏ j, q.appLE V W hW (c j (i j))) •
        (N.X n).res hW (χ.app V (fun j => ⟨d j, w j (i j)⟩) n) := by
  let := Module.compHom Γ(N.X n, W) (q.appLE V W hW).hom
  have hupd : ∀ (z : ∀ j, Γ((M j).X (d j), V)) (a : κ) (v : Γ((M a).X (d a), V)),
      (fun j => (⟨d j, Function.update z a v j⟩ : GradedSection (M j) V)) =
        Function.update (fun j => (⟨d j, z j⟩ : GradedSection (M j) V)) a ⟨d a, v⟩ :=
    fun z a v => funext fun j => Function.apply_update
      (fun j (t : Γ((M j).X (d j), V)) => (⟨d j, t⟩ : GradedSection (M j) V)) z a v j
  let F : MultilinearMap Γ(S, V) (fun j => Γ((M j).X (d j), V)) Γ(N.X n, W) :=
    { toFun := fun z => (N.X n).res hW (χ.app V (fun j => ⟨d j, z j⟩) n)
      map_update_add' := fun {inst} z a v w => by
        obtain rfl : inst = LinearOrder.toDecidableEq := Subsingleton.elim _ _
        rw [hupd, hupd, hupd, χ.map_add]
        exact _root_.map_add ((N.X n).presheaf.map (homOfLE hW).op).hom _ _
      map_update_smul' := fun {inst} z a r v => by
        obtain rfl : inst = LinearOrder.toDecidableEq := Subsingleton.elim _ _
        rw [hupd, hupd, χ.map_smul, res_smul]
        refine congrArg (· • _) ?_
        rw [Scheme.Hom.appLE]
        rfl }
  change F (fun j => ∑ i, c j i • w j i) = _
  rw [F.map_sum]
  refine Finset.sum_congr rfl fun i _ => (F.map_smul_univ (fun j => c j (i j)) _).trans ?_
  change q.appLE V W hW (∏ j, c j (i j)) • F (fun j => w j (i j)) = _
  rw [map_prod]
  rfl

end AlgebraicGeometry.Scheme.ComplexMultilinearMap

namespace DerivedGeometry.SmoothCrystals

attribute [local instance] sectionsAlgebra

variable {k : Type u} [CommRing k] {T S X : Over (Spec (CommRingCat.of k))}

/-- Pullback along a composite is the composite of the pullbacks. -/
theorem pointMap_comp (q : T ⟶ S) (g : S ⟶ X) {U : X.left.Opens} {V : S.left.Opens}
    {W : T.left.Opens} (hV : V ≤ g.left ⁻¹ᵁ U) (hW : W ≤ q.left ⁻¹ᵁ V)
    (hWU : W ≤ (q ≫ g).left ⁻¹ᵁ U) (r : Γ(X.left, U)) :
    pointMap q V W hW (pointMap g U V hV r) = pointMap (q ≫ g) U W hWU r :=
  congr($(Scheme.Hom.appLE_comp_appLE q.left g.left U V W hV hW) r)

variable [Smooth X.hom] {ι : Type} [Fintype ι] [LinearOrder ι]
  {K : ι → CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ}
  {g h : S ⟶ X} {κ : Type} [Fintype κ] [LinearOrder κ] {σ : κ → Type} [∀ j, Fintype (σ j)]
  [∀ j, LinearOrder (σ j)] {M : κ → CochainComplex S.left.Modules ℤ}
  {N : CochainComplex T.left.Modules ℤ}

/-- Transporting the inner maps of a composite gives a transport of the composite. -/
theorem isTransport_comp (hgh : InfinitesimallyClose g.left h.left) (q : T ⟶ S)
    (e : (Σ j, σ j) ≃ ι) (he : ∀ j, StrictMono fun a => e ⟨j, a⟩)
    {v : ∀ j, ComplexMultilinearMap h.left
      (fun a : σ j => (forgetActionComplex X).obj (K (e ⟨j, a⟩))) (M j)}
    {v' : ∀ j, ComplexMultilinearMap g.left
      (fun a : σ j => (forgetActionComplex X).obj (K (e ⟨j, a⟩))) (M j)}
    (hv : ∀ j m, IsTransport (DegreeMultilinearMap.ofMap (v j) m) (.ofMap (v' j) m))
    (χ : ComplexMultilinearMap q.left M N) (n : ℤ) :
    IsTransport (g := q ≫ g) (h := q ≫ h)
      (DegreeMultilinearMap.ofMap (ComplexMultilinearMap.comp
        (K := fun i => (forgetActionComplex X).obj (K i)) e he v χ) n)
      (DegreeMultilinearMap.ofMap (ComplexMultilinearMap.comp
        (K := fun i => (forgetActionComplex X).obj (K i)) e he v' χ) n) := by
  refine isTransport_of_forall_exists (hgh.comp_left q.left) _ _ fun U hU x y hy => ?_
  obtain ⟨V, hV, hyV, hgV⟩ := exists_isAffineOpen_mem_and_subset (x := q.left y)
    (U := g.left ⁻¹ᵁ U) hy
  obtain ⟨W, hW, hyW, hqW⟩ := exists_isAffineOpen_mem_and_subset (x := y)
    (U := q.left ⁻¹ᵁ V) hyV
  have hWV : W ≤ q.left ⁻¹ᵁ V := hqW
  have hgV' : V ≤ g.left ⁻¹ᵁ U := hgV
  have hhV : V ≤ h.left ⁻¹ᵁ U := hgV'.trans_eq (hgh.preimage_eq U)
  refine ⟨W, hW, hWV.trans (q.left.preimage_mono hgV'), hyW, ?_⟩
  choose τ hτ c P hP using fun j => exists_isExpansion_pointMap (ι := σ j) hgh hU hV hgV'
  let c' (i : ∀ j, τ j) : Γ(T.left, W) := ∏ j, pointMap q V W hWV (c j (i j))
  let P' (i : ∀ j, τ j) (a : ι) := P (e.symm a).1 (i (e.symm a).1) (e.symm a).2
  have hexp : IsExpansion (pointMap (q ≫ h) U W (hWV.trans (q.left.preimage_mono hhV)))
      (fun r => ∏ a, pointMap (q ≫ g) U W (hWV.trans (q.left.preimage_mono hgV')) (r a)) c' P' := by
    intro r
    have h₀ := IsExpansion.blocks e (fun j => (hP j).map (pointMap q V W hWV).toRingHom) r
    simp only [Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_prod,
      pointMap_comp q g hgV' hWV (hWV.trans (q.left.preimage_mono hgV')),
      pointMap_comp q h hhV hWV (hWV.trans (q.left.preimage_mono hhV))] at h₀
    refine Eq.trans ?_ h₀
    refine (e.prod_comp _).symm.trans ?_
    exact Fintype.prod_sigma _
  rw [transportValue_eq _ (g := q ≫ g) (h := q ≫ h) (hgh.comp_left q.left) hU hW _ x hexp]
  let d (j : κ) : ℤ := ∑ a, (x (e ⟨j, a⟩)).1
  let sgn := (ComplexMultilinearMap.koszulExponent (fun i => (e.symm i).1)
    fun i => (x i).1).negOnePow
  have hres : ∀ {u : S ⟶ X} (hu : V ≤ u.left ⁻¹ᵁ U) (w : ∀ j, ComplexMultilinearMap u.left
      (fun a : σ j => (forgetActionComplex X).obj (K (e ⟨j, a⟩))) (M j))
      (hWu : W ≤ q.left ⁻¹ᵁ (u.left ⁻¹ᵁ U))
      (x' : ∀ i, GradedSection ((forgetActionComplex X).obj (K i)) U),
      (N.X n).res hWu (χ.app (u.left ⁻¹ᵁ U)
          (ComplexMultilinearMap.innerValues (K := fun i => (forgetActionComplex X).obj (K i))
            e w U x') n) =
        (N.X n).res hWV (χ.app V (fun j => ⟨∑ a, (x' (e ⟨j, a⟩)).1,
          ((M j).X _).res hu ((w j).app U (fun a => x' (e ⟨j, a⟩))
            (∑ a, (x' (e ⟨j, a⟩)).1))⟩) n) := by
    intro u hu w hWu x'
    have h₀ := congrArg ((N.X n).res hWV) (χ.naturality (homOfLE hu) (ComplexMultilinearMap.innerValues
      (K := fun i => (forgetActionComplex X).obj (K i)) e w U x') n)
    refine Eq.trans ?_ h₀
    exact (res_res _ _ _).symm
  have hinner : ∀ j, ((M j).X (d j)).res hgV' ((v' j).app U (fun a => x (e ⟨j, a⟩)) (d j)) =
      ∑ i, c j i • ((M j).X (d j)).res hhV ((v j).app U
        (orbitTuple (K := fun a => K (e ⟨j, a⟩)) hU (fun a => x (e ⟨j, a⟩)) (P j i)) (d j)) :=
    fun j => hv j (d j) U hU V hV hgV' hhV _ (τ j) (c j) (P j) (hP j)
  have horb : ∀ (i : ∀ j, τ j) (j : κ), (fun a => orbitTuple hU x (P' i) (e ⟨j, a⟩)) =
      orbitTuple (K := fun a => K (e ⟨j, a⟩)) hU (fun a => x (e ⟨j, a⟩)) (P j (i j)) := by
    intro i j
    funext a
    refine congrArg (fun Q => (⟨(x (e ⟨j, a⟩)).1, termOrbit hU (K (e ⟨j, a⟩)) (x (e ⟨j, a⟩)).2 Q⟩ :
      GradedSection ((forgetActionComplex X).obj (K (e ⟨j, a⟩))) U)) ?_
    exact congrArg (fun p : Σ j, σ j => P p.1 (i p.1) p.2) (e.symm_apply_apply ⟨j, a⟩)
  refine (map_zsmul ((N.X n).presheaf.map _).hom (sgn : ℤ) _).trans ?_
  have key : (N.X n).res hWV (χ.app V (fun j => ⟨d j,
      ((M j).X (d j)).res hgV' ((v' j).app U (fun a => x (e ⟨j, a⟩)) (d j))⟩) n) =
      ∑ i : ∀ j, τ j, c' i • (N.X n).res hWV (χ.app V (fun j => ⟨d j,
        ((M j).X (d j)).res hhV ((v j).app U
          (orbitTuple (K := fun a => K (e ⟨j, a⟩)) hU (fun a => x (e ⟨j, a⟩)) (P j (i j))) (d j))⟩) n) := by
    simp only [hinner]
    exact χ.res_app_sum_smul hWV d c _ n
  refine Eq.trans (congrArg ((sgn : ℤ) • ·) ((hres hgV' v' _ x).trans key)) ?_
  rw [Finset.smul_sum, expansionValue]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine (smul_comm _ (c' i) _).trans (congrArg (c' i • ·) ?_)
  refine Eq.trans ?_ (map_zsmul ((N.X n).presheaf.map _).hom (sgn : ℤ) _).symm
  refine congrArg ((sgn : ℤ) • ·) (Eq.trans ?_ (hres hhV v _ (orbitTuple hU x (P' i))).symm)
  refine congrArg (fun z => (N.X n).res hWV (χ.app V z n)) (funext fun j => ?_)
  exact congrArg (fun z => (⟨d j, ((M j).X (d j)).res hhV ((v j).app U z (d j))⟩ :
    GradedSection (M j) V)) (horb i j).symm

variable [IsSeparated X.hom]

/-- Composition commutes with transport of the inner maps. -/
theorem comp_transportComplex (hgh : InfinitesimallyClose g.left h.left) (q : T ⟶ S)
    (e : (Σ j, σ j) ≃ ι) (he : ∀ j, StrictMono fun a => e ⟨j, a⟩)
    (v : ∀ j, ComplexMultilinearMap h.left
      (fun a : σ j => (forgetActionComplex X).obj (K (e ⟨j, a⟩))) (M j))
    (χ : ComplexMultilinearMap q.left M N) :
    ComplexMultilinearMap.comp (K := fun i => (forgetActionComplex X).obj (K i)) e he
        (fun j => transportComplex hgh (v j)) χ =
      transportComplex (g := q ≫ g) (h := q ≫ h) (hgh.comp_left q.left)
        (ComplexMultilinearMap.comp (K := fun i => (forgetActionComplex X).obj (K i)) e he v χ) :=
  eq_transportComplex (g := q ≫ g) (h := q ≫ h) (hgh.comp_left q.left) fun n =>
    isTransport_comp hgh q e he (fun j m => isTransport_transportComplex hgh (v j) m) χ n

end DerivedGeometry.SmoothCrystals
