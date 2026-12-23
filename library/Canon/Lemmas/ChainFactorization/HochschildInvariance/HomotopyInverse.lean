/-
Homotopy inverses of the linear parts of A∞ functors.
-/
import Canon.Lemmas.ChainFactorization.HochschildInvariance.LeadingTerms
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Homotopy inverses

Over a field, let an A∞ functor be bijective on objects and an isomorphism on the cohomology of the
morphism complexes.  Then its linear part has a homotopy inverse that respects degrees and the ends
of morphisms: the mapping cone is acyclic, so it has a contraction.

* `ChainFactorization.exists_gradedContraction`: acyclic graded vector spaces are contractible.
* `ChainFactorization.exists_homotopyInverse`: the homotopy inverse.
-/

universe w u u'

open CategoryTheory GradedLinearQuiver Quiver

namespace ChainFactorization

noncomputable section

/-- **Acyclic graded vector spaces are contractible**, by a contraction that respects the grading.
The grading is given by subspaces on which linear maps may be prescribed. -/
theorem exists_gradedContraction {K : Type*} [Field K] {E : Type*} [AddCommGroup E] [Module K E]
    {I : Type*} (s : I ≃ I) (P : I → Submodule K E) (δ : E →ₗ[K] E)
    (hδ : ∀ i, ∀ x ∈ P i, δ x ∈ P (s i)) (hsq : ∀ x, δ (δ x) = 0)
    (hex : ∀ i, ∀ x ∈ P (s i), δ x = 0 → ∃ u ∈ P i, δ u = x)
    (hp : ∀ τ : I → E →ₗ[K] E, ∃ T : E →ₗ[K] E, ∀ i, ∀ x ∈ P i, T x = τ i x)
    (hspan : ∀ f g : E →ₗ[K] E, (∀ i, ∀ x ∈ P i, f x = g x) → f = g) :
    ∃ c : E →ₗ[K] E, (∀ i, ∀ x ∈ P (s i), c x ∈ P i) ∧ ∀ x, δ (c x) + c (δ x) = x := by
  have h : ∀ i, ∃ τ : E →ₗ[K] E, (∀ x, τ x ∈ P i) ∧ ∀ x ∈ P i, δ (τ (δ x)) = δ x := by
    intro i
    let φ : P i →ₗ[K] E := δ ∘ₗ (P i).subtype
    obtain ⟨r, hr⟩ := φ.rangeRestrict.exists_rightInverse_of_surjective φ.range_rangeRestrict
    obtain ⟨ψ, hψ⟩ := r.exists_extend
    refine ⟨(P i).subtype ∘ₗ ψ, fun x => (ψ x).2, fun x hx => ?_⟩
    have h₁ : ψ (δ x) = r ⟨δ x, ⟨x, hx⟩, rfl⟩ :=
      LinearMap.congr_fun hψ (⟨δ x, ⟨x, hx⟩, rfl⟩ : φ.range)
    have h₂ := LinearMap.congr_fun hr ⟨δ x, ⟨x, hx⟩, rfl⟩
    show δ (ψ (δ x)) = δ x
    rw [h₁]
    exact congrArg Subtype.val h₂
  choose τ hτ hτδ using h
  obtain ⟨σ, hσ⟩ := hp fun j => τ (s.symm j)
  have hσ' : ∀ i, ∀ x ∈ P (s i), σ x = τ i x := fun i x hx => by
    rw [hσ _ x hx, s.symm_apply_apply]
  refine ⟨σ ∘ₗ (LinearMap.id - σ ∘ₗ δ), fun i x hx => ?_, fun x => ?_⟩
  · have h₁ : x - σ (δ x) ∈ P (s i) := sub_mem hx (hσ' _ _ (hδ _ x hx) ▸ hτ _ _)
    exact (hσ' i _ h₁).symm ▸ hτ i _
  · refine LinearMap.congr_fun (hspan (δ ∘ₗ σ ∘ₗ (LinearMap.id - σ ∘ₗ δ) +
      σ ∘ₗ (LinearMap.id - σ ∘ₗ δ) ∘ₗ δ) LinearMap.id fun j x hx => ?_) x
    obtain ⟨i, rfl⟩ := s.surjective j
    have h₁ : σ (δ x) = τ (s i) (δ x) := hσ' _ _ (hδ _ x hx)
    obtain ⟨u, hu, hux⟩ := hex i (x - σ (δ x)) (sub_mem hx (h₁ ▸ hτ _ _)) (by
      rw [map_sub, h₁, hτδ _ x hx, sub_self])
    have h₂ : δ (σ (x - σ (δ x))) = x - σ (δ x) := by
      rw [← hux, hσ' i _ (hδ i u hu), hτδ i u hu]
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      h₂, hsq, map_zero, sub_zero, sub_add_cancel]

section Ends

variable {K : Type w} [CommRing K] (Q : GradedLinearQuiver.{w, u} K)
  {R : GradedLinearQuiver.{w, u'} K}

/-- The morphisms from `X` to `Y` of degree `n` among all morphisms. -/
def arrowsDeg (X Y : Q.Obj) (n : ℤ) : Submodule K (Arrows Q) :=
  (Q.homDeg X Y n).map (arrowsIncl Q X Y)

variable {Q}

theorem arrowsIncl_mem {X Y : Q.Obj} (e : X ⟶ Y) : arrowsIncl Q X Y e.2.1 ∈ arrowsDeg Q X Y e.1 :=
  ⟨_, e.2.2, rfl⟩

/-- A map of morphisms that maps objects by `τ` and shifts degrees by `j`. -/
def RespectsEnds (a : Arrows Q →ₗ[K] Arrows R) (τ : Q.Obj → R.Obj) (j : ℤ) : Prop :=
  ∀ X Y n, ∀ x ∈ arrowsDeg Q X Y n, a x ∈ arrowsDeg R (τ X) (τ Y) (n + j)

variable (A : AInfinityCategory Q) {B : AInfinityCategory R} (F : AInfinityFunctor A B)

theorem respectsEnds_arrowD : RespectsEnds (arrowD A) id 1 := by
  rintro X Y n _ ⟨x, hx, rfl⟩
  exact ⟨_, A.mu1_mem ⟨x, hx⟩, (arrowD_incl (⟨n, x, hx⟩ : X ⟶ Y)).symm⟩

variable {A}

theorem respectsEnds_arrowMap : RespectsEnds (arrowMap F) F.obj 0 := by
  rintro X Y n _ ⟨x, hx, rfl⟩
  refine ⟨_, ?_, (arrowMap_incl F (⟨n, x, hx⟩ : X ⟶ Y)).symm⟩
  have h := F.map_mem (Path.nil.cons (⟨n, x, hx⟩ : X ⟶ Y))
  convert h using 2
  simp [pathDeg]

theorem arrowD_arrowD (x : Arrows Q) : arrowD A (arrowD A x) = 0 := by
  refine LinearMap.congr_fun (arrows_ext (f := arrowD A ∘ₗ arrowD A) (g := 0) fun X Y e => ?_) x
  have h : (splitSum (Path.nil.cons e) fun _ a r => splitSum r fun _ b c =>
      ((shiftedSign a).negOnePow : ℤ) • A.μ ((a.cons (muArrow A b)).comp c)) = 0 :=
    A.relation (Path.nil.cons e)
  have h₀ := fun {X Y Z : Q.Obj} (p : Path X Y) (s : Path Y Z) =>
    (isArrowLinear_mu A).eq_zero p (muArrow A .nil) (A.μ_nil Y) s
  simp only [splitSum_cons_last, splitSum_nil, h₀, smul_zero, add_zero, zero_add] at h
  rw [LinearMap.comp_apply, arrowD_incl, LinearMap.zero_apply]
  rw [show shiftedSign (.nil : Path X X) = 0 from rfl, Int.negOnePow_zero, Units.val_one, one_smul,
    Path.comp_nil] at h
  exact (arrowD_incl (muArrow A (Path.nil.cons e))).trans ((congrArg _ h).trans (map_zero _))

theorem arrowD_arrowMap (x : Arrows Q) : arrowD B (arrowMap F x) = arrowMap F (arrowD A x) := by
  refine LinearMap.congr_fun (arrows_ext (f := arrowD B ∘ₗ arrowMap F) (g := arrowMap F ∘ₗ arrowD A)
    fun X Y e => ?_) x
  have h := blockSum_mu F (Path.nil.cons e)
  have h₀ := fun {X Y Z : Q.Obj} (p : Path X Y) (s : Path Y Z) =>
    (isArrowLinear_map F).eq_zero p (muArrow A .nil) (A.μ_nil Y) s
  simp only [blockSum_cons, blockSum_nil, splitSum_cons_last, splitSum_nil, h₀, smul_zero, add_zero,
    zero_add] at h
  rw [LinearMap.comp_apply, LinearMap.comp_apply, arrowD_incl, arrowMap_incl]
  rw [show shiftedSign (.nil : Path X X) = 0 from rfl, Int.negOnePow_zero, Units.val_one, one_smul,
    Path.comp_nil] at h
  exact (arrowD_incl (mapArrow F (Path.nil.cons e))).trans
    ((congrArg _ h).trans (arrowMap_incl F (muArrow A (Path.nil.cons e))).symm)

theorem arrowsIncl_injective (X Y : Q.Obj) : Function.Injective (arrowsIncl Q X Y) := by
  classical
  exact DirectSum.of_injective (β := fun p : Q.Obj × Q.Obj => Q.Hom p.1 p.2) (X, Y)

variable {F} in
/-- An A∞ functor that is injective on cohomology, on all morphisms. -/
theorem exists_arrowD_eq (hF : F.IsCohomologicallyFullyFaithful) {X Y : Q.Obj} {n : ℤ}
    {x : Arrows Q} (hx : x ∈ arrowsDeg Q X Y (n + 1)) (hdx : arrowD A x = 0) {y : Arrows R}
    (hy : y ∈ arrowsDeg R (F.obj X) (F.obj Y) n) (hxy : arrowMap F x = arrowD B y) :
    ∃ z ∈ arrowsDeg Q X Y n, arrowD A z = x := by
  obtain ⟨x, hx, rfl⟩ := hx
  obtain ⟨y, hy, rfl⟩ := hy
  have h := (hF X Y (n + 1)).1 ⟨x, hx⟩
  rw [add_sub_cancel_right] at h
  obtain ⟨z, hz⟩ := h
    (arrowsIncl_injective _ _ ((arrowD_incl (⟨_, x, hx⟩ : X ⟶ Y)).symm.trans
      (hdx.trans (map_zero _).symm)))
    ⟨⟨y, hy⟩, arrowsIncl_injective _ _ ((arrowD_incl (⟨_, y, hy⟩ : F.obj X ⟶ F.obj Y)).symm.trans
      (hxy.symm.trans (arrowMap_incl F (⟨_, x, hx⟩ : X ⟶ Y))))⟩
  exact ⟨_, ⟨z, z.2, rfl⟩, (arrowD_incl (⟨_, z⟩ : X ⟶ Y)).trans (congrArg _ hz)⟩

variable {F} in
/-- An A∞ functor that is surjective on cohomology, on all morphisms. -/
theorem exists_arrowMap_sub_eq (hF : F.IsCohomologicallyFullyFaithful) {X Y : Q.Obj} {n : ℤ}
    {y : Arrows R} (hy : y ∈ arrowsDeg R (F.obj X) (F.obj Y) (n + 1)) (hdy : arrowD B y = 0) :
    ∃ z ∈ arrowsDeg Q X Y (n + 1), arrowD A z = 0 ∧
      ∃ v ∈ arrowsDeg R (F.obj X) (F.obj Y) n, arrowD B v = arrowMap F z - y := by
  obtain ⟨y, hy, rfl⟩ := hy
  have h := (hF X Y (n + 1)).2 ⟨y, hy⟩
  rw [add_sub_cancel_right] at h
  obtain ⟨z, hz, v, hv⟩ := h
    (arrowsIncl_injective _ _ ((arrowD_incl (⟨_, y, hy⟩ : F.obj X ⟶ F.obj Y)).symm.trans
      (hdy.trans (map_zero _).symm)))
  refine ⟨_, ⟨z, z.2, rfl⟩,
    (arrowD_incl (⟨_, z⟩ : X ⟶ Y)).trans ((congrArg _ hz).trans (map_zero _)), _, ⟨v, v.2, rfl⟩,
    (arrowD_incl (⟨_, v⟩ : F.obj X ⟶ F.obj Y)).trans ((congrArg _ hv).trans ?_)⟩
  rw [map_sub]
  exact congrArg (· - _) (arrowMap_incl F (⟨_, z⟩ : X ⟶ Y)).symm

end Ends

section Inverse

variable {K : Type w} [Field K] {Q : GradedLinearQuiver.{w, u} K}
  {R : GradedLinearQuiver.{w, u'} K} {A : AInfinityCategory Q} {B : AInfinityCategory R}
  (F : AInfinityFunctor A B)

/-- **Homotopy inverse.** Over a field, the linear part of an A∞ functor that is bijective on
objects and an isomorphism on cohomology has a homotopy inverse `g`, which respects degrees and the
ends of morphisms, as do the homotopies. -/
theorem exists_homotopyInverse (hobj : Function.Bijective F.obj)
    (hF : F.IsCohomologicallyFullyFaithful) :
    ∃ (τ : R.Obj → Q.Obj) (g : Arrows R →ₗ[K] Arrows Q) (h : Arrows Q →ₗ[K] Arrows Q)
      (k : Arrows R →ₗ[K] Arrows R), RespectsEnds g τ 0 ∧ RespectsEnds h id (-1) ∧
        RespectsEnds k id (-1) ∧ (∀ X, τ (F.obj X) = X) ∧ (∀ X, F.obj (τ X) = X) ∧
        (∀ x, g (arrowD B x) = arrowD A (g x)) ∧
        (∀ x, arrowD A (h x) + h (arrowD A x) = g (arrowMap F x) - x) ∧
        ∀ x, arrowD B (k x) + k (arrowD B x) = arrowMap F (g x) - x := by
  let e : Q.Obj ≃ R.Obj := Equiv.ofBijective F.obj hobj
  let P (i : Q.Obj × Q.Obj × ℤ) : Submodule K (Arrows R × Arrows Q) :=
    (arrowsDeg R (F.obj i.1) (F.obj i.2.1) i.2.2).prod (arrowsDeg Q i.1 i.2.1 (i.2.2 + 1))
  let s : Q.Obj × Q.Obj × ℤ ≃ Q.Obj × Q.Obj × ℤ :=
    (Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr (Equiv.addRight 1))
  let δ : (Arrows R × Arrows Q) →ₗ[K] (Arrows R × Arrows Q) :=
    (LinearMap.inl K _ _ ∘ₗ arrowD B).coprod
      (LinearMap.inl K _ _ ∘ₗ arrowMap F - LinearMap.inr K _ _ ∘ₗ arrowD A)
  have hδ (y : Arrows R) (x : Arrows Q) : δ (y, x) = (arrowD B y + arrowMap F x, -arrowD A x) := by
    simp [δ]
  have hP {X Y : Q.Obj} {n : ℤ} {y : Arrows R} {x : Arrows Q} : (y, x) ∈ P (X, Y, n) ↔
      y ∈ arrowsDeg R (F.obj X) (F.obj Y) n ∧ x ∈ arrowsDeg Q X Y (n + 1) := Submodule.mem_prod
  have key : ∃ c : (Arrows R × Arrows Q) →ₗ[K] (Arrows R × Arrows Q),
      (∀ i, ∀ x ∈ P (s i), c x ∈ P i) ∧ ∀ x, δ (c x) + c (δ x) = x := by
    refine exists_gradedContraction s P δ (fun ⟨X, Y, n⟩ ⟨y, x⟩ hx => ?_) (fun ⟨y, x⟩ => ?_)
      (fun ⟨X, Y, n⟩ ⟨y, x⟩ hx h₀ => ?_) (fun t => ?_) (fun a b hab => ?_)
    · obtain ⟨hy, hx⟩ := hP.1 hx
      rw [hδ]
      refine hP.2 ⟨add_mem (respectsEnds_arrowD B _ _ _ _ hy) ?_,
        neg_mem (respectsEnds_arrowD A _ _ _ _ hx)⟩
      have h := respectsEnds_arrowMap F _ _ _ _ hx
      rwa [add_zero] at h
    · rw [hδ, hδ, map_add, arrowD_arrowD, arrowD_arrowMap, map_neg, map_neg, arrowD_arrowD]
      simp
    · obtain ⟨hy, hx⟩ := hP.1 hx
      rw [hδ] at h₀
      have h₁ : arrowD B y + arrowMap F x = 0 := congrArg Prod.fst h₀
      have h₂ : arrowD A x = 0 := neg_eq_zero.1 (congrArg Prod.snd h₀)
      obtain ⟨x', hx', hdx'⟩ := exists_arrowD_eq hF hx h₂ (neg_mem hy)
        (by rw [map_neg]; exact eq_neg_of_add_eq_zero_right h₁)
      obtain ⟨z, hz, hdz, v, hv, hdv⟩ := exists_arrowMap_sub_eq hF (n := n)
        (y := y + arrowMap F x') (add_mem hy (by simpa using respectsEnds_arrowMap F _ _ _ _ hx'))
        (by rw [map_add, arrowD_arrowMap, hdx', h₁])
      refine ⟨(-v, z - x'), hP.2 ⟨neg_mem hv, sub_mem hz hx'⟩, ?_⟩
      rw [hδ, map_neg, hdv, map_sub, map_sub, hdz, hdx', zero_sub, neg_neg]
      refine Prod.ext ?_ rfl
      show -(arrowMap F z - (y + arrowMap F x')) + (arrowMap F z - arrowMap F x') = y
      abel
    · refine ⟨(ofArrows fun X Y n => t (e.symm X, e.symm Y, n) ∘ₗ LinearMap.inl K _ _ ∘ₗ
        arrowsIncl R X Y ∘ₗ (R.homDeg X Y n).subtype).coprod
          (ofArrows fun X Y n => t (X, Y, n - 1) ∘ₗ LinearMap.inr K _ _ ∘ₗ
            arrowsIncl Q X Y ∘ₗ (Q.homDeg X Y n).subtype), fun ⟨X, Y, n⟩ ⟨y, x⟩ hx => ?_⟩
      obtain ⟨⟨y, hy, rfl⟩, x, hx', rfl⟩ := hP.1 hx
      rw [LinearMap.coprod_apply]
      refine (congrArg₂ (· + ·) (ofArrows_incl _ (⟨n, y, hy⟩ : F.obj X ⟶ F.obj Y))
        (ofArrows_incl _ (⟨n + 1, x, hx'⟩ : X ⟶ Y))).trans ?_
      show t (e.symm (e X), e.symm (e Y), n) _ + t (X, Y, n + 1 - 1) _ = _
      rw [e.symm_apply_apply, e.symm_apply_apply, add_sub_cancel_right, ← map_add]
      simp
    · refine LinearMap.prod_ext (arrows_ext fun X' Y' f => ?_) (arrows_ext fun X Y f => ?_)
      · obtain ⟨X, rfl⟩ := hobj.2 X'
        obtain ⟨Y, rfl⟩ := hobj.2 Y'
        exact hab (X, Y, f.1) _ (hP.2 ⟨arrowsIncl_mem f, zero_mem _⟩)
      · exact hab (X, Y, f.1 - 1) _
          (hP.2 ⟨zero_mem _, by rw [sub_add_cancel]; exact arrowsIncl_mem f⟩)
  obtain ⟨c, hc, hcδ⟩ := key
  have hc' {X Y : Q.Obj} {n : ℤ} {y : Arrows R} {x : Arrows Q}
      (hy : y ∈ arrowsDeg R (F.obj X) (F.obj Y) n) (hx : x ∈ arrowsDeg Q X Y (n + 1)) :
      (c (y, x)).1 ∈ arrowsDeg R (F.obj X) (F.obj Y) (n - 1) ∧
        (c (y, x)).2 ∈ arrowsDeg Q X Y n := by
    have h := hP.1 (hc (X, Y, n - 1) (y, x) (by
      show (y, x) ∈ P (X, Y, n - 1 + 1)
      rw [sub_add_cancel]
      exact hP.2 ⟨hy, hx⟩))
    rwa [sub_add_cancel] at h
  have h₁ (y : Arrows R) :
      (arrowD B (c (y, 0)).1 + arrowMap F (c (y, 0)).2 + (c (arrowD B y, 0)).1,
        -arrowD A (c (y, 0)).2 + (c (arrowD B y, 0)).2) = (y, 0) := by
    have h := hcδ (y, 0)
    rwa [hδ y 0, map_zero, map_zero, neg_zero, add_zero, ← Prod.mk.eta (p := c (y, 0)), hδ] at h
  have h₂ (x : Arrows Q) :
      (arrowD B (c (0, x)).1 + arrowMap F (c (0, x)).2 + (c (arrowMap F x, -arrowD A x)).1,
        -arrowD A (c (0, x)).2 + (c (arrowMap F x, -arrowD A x)).2) = (0, x) := by
    have h := hcδ (0, x)
    rwa [hδ 0 x, map_zero, zero_add, ← Prod.mk.eta (p := c (0, x)), hδ] at h
  refine ⟨e.symm, LinearMap.snd K _ _ ∘ₗ c ∘ₗ LinearMap.inl K _ _,
    LinearMap.snd K _ _ ∘ₗ c ∘ₗ LinearMap.inr K _ _,
    -(LinearMap.fst K _ _ ∘ₗ c ∘ₗ LinearMap.inl K _ _), fun X' Y' n y hy => ?_,
    fun X Y n x hx => ?_, fun X' Y' n y hy => ?_, e.symm_apply_apply, e.apply_symm_apply,
    fun y => ?_, fun x => ?_, fun y => ?_⟩
  · obtain ⟨X, rfl⟩ := hobj.2 X'
    obtain ⟨Y, rfl⟩ := hobj.2 Y'
    show _ ∈ arrowsDeg Q (e.symm (e X)) (e.symm (e Y)) _
    rw [e.symm_apply_apply, e.symm_apply_apply, add_zero]
    exact (hc' hy (zero_mem _)).2
  · exact (hc' (n := n - 1) (zero_mem _) (by rwa [sub_add_cancel])).2
  · obtain ⟨X, rfl⟩ := hobj.2 X'
    obtain ⟨Y, rfl⟩ := hobj.2 Y'
    exact neg_mem (hc' hy (zero_mem _)).1
  · exact (neg_add_eq_zero.1 (congrArg Prod.snd (h₁ y))).symm
  · have h : -arrowD A (c (0, x)).2 + (c (arrowMap F x, -arrowD A x)).2 = x :=
      congrArg Prod.snd (h₂ x)
    have h' : c (arrowMap F x, -arrowD A x) = c (arrowMap F x, 0) - c (0, arrowD A x) := by
      rw [← map_sub, Prod.mk_sub_mk, sub_zero, zero_sub]
    rw [h', Prod.snd_sub] at h
    show arrowD A (c (0, x)).2 + (c (0, arrowD A x)).2 = (c (arrowMap F x, 0)).2 - x
    refine eq_sub_of_add_eq ((congrArg (_ + ·) h.symm).trans ?_)
    abel
  · have h : arrowD B (c (y, 0)).1 + arrowMap F (c (y, 0)).2 + (c (arrowD B y, 0)).1 = y :=
      congrArg Prod.fst (h₁ y)
    show arrowD B (-(c (y, 0)).1) + -(c (arrowD B y, 0)).1 = arrowMap F (c (y, 0)).2 - y
    rw [map_neg]
    refine eq_sub_of_add_eq ((congrArg (_ + ·) h.symm).trans ?_)
    abel

end Inverse

end

end ChainFactorization
