import Canon.Bordism.Unoriented.Ends
import Canon.Lemmas.Bordism.Higher.EmbeddingUnique
import Canon.Lemmas.Bordism.Higher.SlabIsotopy
import Canon.Lemmas.Bordism.Unoriented.Category
import Canon.Lemmas.Bordism.Unoriented.CollarUnique
import Canon.Lemmas.Manifold.IccCurve

/-!
# The class of a slab

A subset of `ℝ^r × ℝ` is cut at two levels. When a bordism is embedded onto the part between the
levels, its ends onto the two cuts, its class is determined by the embeddings of the ends. This file
defines the class as a relation and computes it for the track of an isotopy.

## Main definitions

* `HigherBord.IsSlab T u v e e' f`: the bordism class `f` is that of the part of `T` between the
  levels `u` and `v`, with its ends embedded by `e` and `e'`.

## Main results

* `HigherBord.IsSlab.unique`: the class is determined.
* `HigherBord.IsPlaced.exists_diffeo`: closed manifolds in one place are diffeomorphic.
* `HigherBord.isSlab_isotopy`: the slab swept out by an isotopy is a cylinder.
-/

open Set Function CategoryTheory
open scoped Manifold ContDiff

namespace HigherBord

/-- A map of a product to a vector space with a level is an immersion where its level is an
immersion of the first factor and its other component one of the second. -/
theorem injective_mfderiv_of_level {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} {X : Type*}
    [TopologicalSpace X] [ChartedSpace H₁ X]
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} {Y : Type*}
    [TopologicalSpace Y] [ChartedSpace H₂ Y] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {J : X × Y → V × ℝ} {c : X → ℝ} {p : X × Y}
    (hJ : MDifferentiableAt (I₁.prod I₂) 𝓘(ℝ, V × ℝ) J p) (hc : MDifferentiableAt I₁ 𝓘(ℝ) c p.1)
    (hl : ∀ q, (J q).2 = c q.1) (h1 : Injective (mfderiv I₁ 𝓘(ℝ) c p.1))
    (h2 : Injective (mfderiv I₂ 𝓘(ℝ, V) (fun y => (J (p.1, y)).1) p.2)) :
    Injective (mfderiv (I₁.prod I₂) 𝓘(ℝ, V × ℝ) J p) := by
  have hsnd : mfderiv (I₁.prod I₂) 𝓘(ℝ) (fun q => (J q).2) p =
      (ContinuousLinearMap.snd ℝ V ℝ).comp (mfderiv (I₁.prod I₂) 𝓘(ℝ, V × ℝ) J p) := by
    have h := mfderiv_comp p (g := (Prod.snd : V × ℝ → ℝ)) (I' := 𝓘(ℝ, V × ℝ)) (I'' := 𝓘(ℝ))
      (f := J) differentiableAt_snd.mdifferentiableAt hJ
    rw [mfderiv_eq_fderiv, fderiv_snd] at h
    exact h
  have hfst : mfderiv (I₁.prod I₂) 𝓘(ℝ) (fun q => (J q).2) p =
      (mfderiv I₁ 𝓘(ℝ) c p.1).comp (ContinuousLinearMap.fst ℝ E₁ E₂) := by
    rw [show (fun q => (J q).2) = c ∘ Prod.fst from funext hl]
    exact (mfderiv_comp p hc mdifferentiableAt_fst).trans (by rw [mfderiv_fst]; rfl)
  refine (injective_iff_map_eq_zero (mfderiv (I₁.prod I₂) 𝓘(ℝ, V × ℝ) J p)).2 fun v hv => ?_
  have hv1 : v.1 = 0 := h1 <| by
    have h := DFunLike.congr_fun (hsnd.symm.trans hfst) v
    refine h.symm.trans (Eq.trans ?_ (map_zero _).symm)
    exact congrArg (ContinuousLinearMap.snd ℝ V ℝ) hv
  have hs : MDifferentiableAt I₂ 𝓘(ℝ, V × ℝ) (fun y => J (p.1, y)) p.2 :=
    MDifferentiableAt.comp (g := J) (f := fun y => (p.1, y)) p.2 hJ
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  have hv2 : v.2 = 0 := h2 <| by
    have h := mfderiv_prod_eq_add_apply (v := v) hJ
    rw [hv1] at h
    have h' : mfderiv I₂ 𝓘(ℝ, V × ℝ) (fun y => J (p.1, y)) p.2 v.2 = 0 := by
      refine Eq.trans ?_ (h.symm.trans hv)
      exact ((congrArg₂ (· + ·) (map_zero _) rfl).trans (zero_add _)).symm
    have h3 := mfderiv_comp p.2 (g := (Prod.fst : V × ℝ → V)) (I' := 𝓘(ℝ, V × ℝ)) (I'' := 𝓘(ℝ, V))
      (f := fun y => J (p.1, y)) differentiableAt_fst.mdifferentiableAt hs
    rw [mfderiv_eq_fderiv, fderiv_fst] at h3
    refine (DFunLike.congr_fun h3 v.2).trans (Eq.trans ?_ (map_zero _).symm)
    exact congrArg (ContinuousLinearMap.fst ℝ V ℝ) h'
  exact Prod.ext hv1 hv2

open Unoriented.BordismB (ClosedManifold)
open Unoriented (BordismB)

variable {k r r' : ℕ} {M N M' N' : ClosedManifold k}

/-- The point of `ℝ^∞ × ℝ` that a point of `ℝ^r × ℝ` is. -/
noncomputable def slabPoint (x : (Fin r → ℝ) × ℝ) : (ℕ → ℝ) × ℝ :=
  (extendZero r x.1, x.2)

/-- Points of `ℝ^r × ℝ` are determined as points of `ℝ^∞ × ℝ`. -/
theorem slabPoint_injective : Injective (slabPoint (r := r)) := fun _ _ h =>
  Prod.ext (extendZero_injective r (congrArg Prod.fst h))
    (congrArg (fun z : (ℕ → ℝ) × ℝ => z.2) h)

/-- The map `e` embeds the closed manifold `M` onto the subset `F` of `ℝ^r`. -/
def IsPlaced (F : Set (Fin r → ℝ)) (e : M.carrier → Fin r → ℝ) : Prop :=
  (ContMDiff (𝓡 k) 𝓘(ℝ, Fin r → ℝ) ∞ e ∧ Injective e ∧
    ∀ x, Injective (mfderiv (𝓡 k) 𝓘(ℝ, Fin r → ℝ) e x)) ∧ range e = F

/-- Between the levels `u` and `v` the set `T` is compact and a manifold of dimension `k + 1`, of
which the levels `u` and `v` are regular. -/
structure IsRegularSlab (k : ℕ) (T : Set ((Fin r → ℝ) × ℝ)) (u v : ℝ) : Prop where
  isCompact : IsCompact (T ∩ {y | y.2 ∈ Icc u v})
  equation : ∀ y ∈ T, y.2 ∈ Icc u v → ∃ (c : ℕ) (F : (Fin r → ℝ) × ℝ → Fin c → ℝ),
    c + k = r ∧ IsLocalEquation T y F ∧ (y.2 = u ∨ y.2 = v → ∃ w, fderiv ℝ F y w = 0 ∧ w.2 = 1)

/-- The map `J` embeds the bordism `W` onto the part of `T` between the levels `u` and `v`, with its
ends embedded by `e` at the level `u` and by `e'` at the level `v`. -/
def IsSlabEmbedding (T : Set ((Fin r → ℝ) × ℝ)) (u v : ℝ) (e : M.carrier → Fin r → ℝ)
    (e' : N.carrier → Fin r → ℝ) (W : BordismB M N) (J : W.carrier → (Fin r → ℝ) × ℝ) : Prop :=
  (ContMDiff (𝓡∂ (k + 1)) 𝓘(ℝ, (Fin r → ℝ) × ℝ) ∞ J ∧ Injective J ∧
      ∀ x, Injective (mfderiv (𝓡∂ (k + 1)) 𝓘(ℝ, (Fin r → ℝ) × ℝ) J x)) ∧
    range J = T ∩ {y | y.2 ∈ Icc u v} ∧
    (∀ x, J (W.inEnd x) = (e x, u)) ∧ ∀ y, J (W.outEnd y) = (e' y, v)

/-- The class `f` is that of the part of `T` between the levels `u` and `v`, a bordism with ends
embedded by `e` at the level `u` and by `e'` at the level `v`. -/
def IsSlab (T : Set ((Fin r → ℝ) × ℝ)) (u v : ℝ) (e : M.carrier → Fin r → ℝ)
    (e' : N.carrier → Fin r → ℝ) (f : M ⟶ N) : Prop :=
  ∃ (W : BordismB M N) (J : W.carrier → (Fin r → ℝ) × ℝ),
    IsSlabEmbedding T u v e e' W J ∧ f = Unoriented.BordismB.Hom.mk W

/-- **The class of a slab is determined**, also when the slab lies in two vector spaces. -/
theorem IsSlab.unique {T : Set ((Fin r → ℝ) × ℝ)} {T' : Set ((Fin r' → ℝ) × ℝ)} {u v : ℝ}
    {e : M.carrier → Fin r → ℝ} {e' : N.carrier → Fin r → ℝ} {a : M.carrier → Fin r' → ℝ}
    {a' : N.carrier → Fin r' → ℝ} {f g : M ⟶ N} (hf : IsSlab T u v e e' f)
    (hg : IsSlab T' u v a a' g)
    (hT : slabPoint '' (T ∩ {y | y.2 ∈ Icc u v}) = slabPoint '' (T' ∩ {y | y.2 ∈ Icc u v}))
    (he : ∀ x, extendZero r (e x) = extendZero r' (a x))
    (he' : ∀ y, extendZero r (e' y) = extendZero r' (a' y)) : f = g := by
  obtain ⟨W, J, ⟨⟨hJ, hJi, hJd⟩, hJr, hJ0, hJ1⟩, rfl⟩ := hf
  obtain ⟨W', J', ⟨⟨hJ', hJi', hJd'⟩, hJr', hJ0', hJ1'⟩, rfl⟩ := hg
  let L : ∀ r : ℕ, ((Fin r → ℝ) × ℝ) ≃L[ℝ] ((Fin r → ℝ) × (Fin 1 → ℝ)) := fun r =>
    (ContinuousLinearEquiv.refl ℝ (Fin r → ℝ)).prodCongr
      (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm
  have hLs : ∀ r, ContMDiff 𝓘(ℝ, (Fin r → ℝ) × ℝ) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) ∞ (L r) :=
    fun r => (L r).contDiff.contMDiff
  have hd : ∀ {r : ℕ} {W : BordismB M N} {J : W.carrier → (Fin r → ℝ) × ℝ}
      (_ : ContMDiff (𝓡∂ (k + 1)) 𝓘(ℝ, (Fin r → ℝ) × ℝ) ∞ J)
      (_ : ∀ x, Injective (mfderiv (𝓡∂ (k + 1)) 𝓘(ℝ, (Fin r → ℝ) × ℝ) J x)) (x : W.carrier),
      Injective (mfderiv (𝓡∂ (k + 1)) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) (L r ∘ J) x) := by
    intro r W J hJ hJd x
    rw [mfderiv_comp x ((hLs r).mdifferentiableAt (by simp)) (hJ.mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv, ContinuousLinearEquiv.fderiv]
    exact (L r).injective.comp (hJd x)
  have hpt : ∀ {r r' : ℕ} {x : (Fin r → ℝ) × ℝ} {y : (Fin r' → ℝ) × ℝ},
      Total.toInf ((L r x).1, (L r x).2, ExtSimplex.vertex 0) =
        Total.toInf ((L r' y).1, (L r' y).2, (ExtSimplex.vertex 0 : ExtSimplex 0)) ↔
      slabPoint x = slabPoint y := fun {r r' x y} =>
    ⟨fun h => Prod.ext (congrArg (fun z : TotalInf 1 0 => z.1) h)
      (congrArg (fun z : TotalInf 1 0 => z.2.1 0) h),
    fun h => Prod.ext (congrArg (fun z : (ℕ → ℝ) × ℝ => z.1) h) (Prod.ext (funext fun _ =>
      congrArg (fun z : (ℕ → ℝ) × ℝ => z.2) h) rfl)⟩
  obtain ⟨ψ, hψ⟩ := exists_diffeomorph_of_range_toInf_eq (ExtSimplex.vertex 0)
    ((hLs r).comp hJ) ((L r).injective.comp hJi) (hd hJ hJd)
    ((hLs r').comp hJ') ((L r').injective.comp hJi') (hd hJ' hJd') <| by
      rw [← hJr, ← hJr', ← range_comp, ← range_comp] at hT
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨x, rfl⟩
        obtain ⟨y, hy⟩ := hT.le (mem_range_self x)
        exact ⟨y, hpt.2 hy⟩
      · rintro _ ⟨y, rfl⟩
        obtain ⟨x, hx⟩ := hT.ge (mem_range_self y)
        exact ⟨x, hpt.2 hx⟩
  have hψ' : ∀ x, slabPoint (J' (ψ x)) = slabPoint (J x) := fun x => hpt.1 (hψ x)
  refine Unoriented.BordismB.Hom.mk_eq_mk (Unoriented.BordismB.equiv_of_boundary ψ (fun x => ?_)
    fun y => ?_)
  · refine hJi' (slabPoint_injective ((hψ' _).trans ?_))
    refine (congrArg slabPoint (hJ0 x)).trans (Eq.trans ?_ (congrArg slabPoint (hJ0' x)).symm)
    exact Prod.ext (he x) rfl
  · refine hJi' (slabPoint_injective ((hψ' _).trans ?_))
    refine (congrArg slabPoint (hJ1 y)).trans (Eq.trans ?_ (congrArg slabPoint (hJ1' y)).symm)
    exact Prod.ext (he' y) rfl

variable {T : Set ((Fin r → ℝ) × ℝ)} {u v : ℝ} {e : M.carrier → Fin r → ℝ}
  {e' : N.carrier → Fin r → ℝ} {f : M ⟶ N}

/-- The class of the bordism that a diffeomorphism is. -/
noncomputable abbrev diffeoClass (φ : M.carrier ≃ₘ^∞⟮𝓡 k, 𝓡 k⟯ N.carrier) : M ⟶ N :=
  Unoriented.BordismB.Hom.mk (Unoriented.BordismB.ofDiffeo φ)

/-- The incoming end of a slab under another name. -/
theorem IsSlab.relabelIn (h : IsSlab T u v e e' f) {a : M'.carrier → Fin r → ℝ}
    (φ : M'.carrier ≃ₘ^∞⟮𝓡 k, 𝓡 k⟯ M.carrier) (hφ : ∀ x, e (φ x) = a x) :
    IsSlab T u v a e' (diffeoClass φ ≫ f) := by
  obtain ⟨W, J, ⟨hJ, hJr, hJ0, hJ1⟩, rfl⟩ := h
  exact ⟨W.relabelIn φ, J, ⟨hJ, hJr, fun x => (hJ0 (φ x)).trans (by rw [hφ]), hJ1⟩,
    Unoriented.BordismB.Hom.mk_ofDiffeo_comp_mk φ W⟩

/-- The outgoing end of a slab under another name. -/
theorem IsSlab.relabelOut (h : IsSlab T u v e e' f) {a : N'.carrier → Fin r → ℝ}
    (φ : N.carrier ≃ₘ^∞⟮𝓡 k, 𝓡 k⟯ N'.carrier) (hφ : ∀ x, a (φ x) = e' x) :
    IsSlab T u v e a (f ≫ diffeoClass φ) := by
  obtain ⟨W, J, ⟨hJ, hJr, hJ0, hJ1⟩, rfl⟩ := h
  exact ⟨W.relabelOut φ, J, ⟨hJ, hJr, hJ0, fun y => (hJ1 (φ.symm y)).trans (by
    rw [← hφ, φ.apply_symm_apply])⟩, Unoriented.BordismB.Hom.mk_comp_mk_ofDiffeo φ W⟩

/-- Closed manifolds in one place are diffeomorphic. -/
theorem IsPlaced.exists_diffeo {F : Set (Fin r → ℝ)} {a : M.carrier → Fin r → ℝ}
    {b : N.carrier → Fin r → ℝ} (ha : IsPlaced F a) (hb : IsPlaced F b) :
    ∃ φ : M.carrier ≃ₘ^∞⟮𝓡 k, 𝓡 k⟯ N.carrier, ∀ x, b (φ x) = a x := by
  obtain ⟨⟨ha, hai, had⟩, rfl⟩ := ha
  obtain ⟨⟨hb, hbi, hbd⟩, hr⟩ := hb
  choose Φ hΦ using fun x => hr.ge (mem_range_self x)
  choose Ψ hΨ using fun y => hr.le (mem_range_self y)
  exact ⟨⟨⟨Φ, Ψ, fun x => hai ((hΨ _).trans (hΦ x)), fun y => hbi ((hΦ _).trans (hΨ y))⟩,
    Manifold.contMDiff_of_comp_eq_of_injective_mfderiv hb hbi hbd ha hΦ,
    Manifold.contMDiff_of_comp_eq_of_injective_mfderiv ha hai had hb hΨ⟩, hΦ⟩

/-- **The track of an isotopy.** The slab swept out by an isotopy is a cylinder. -/
theorem isSlab_isotopy {a : ℝ → M.carrier → Fin r → ℝ}
    (ha : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 k)) 𝓘(ℝ, Fin r → ℝ) ∞ fun p : ℝ × M.carrier => a p.1 p.2)
    (hi : ∀ t ∈ Icc (0 : ℝ) 1, Injective (a t))
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, Injective (mfderiv (𝓡 k) 𝓘(ℝ, Fin r → ℝ) (a t) x))
    (hT : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, (p, t) ∈ T ↔ p ∈ range (a t)) :
    IsSlab T 0 1 (a 0) (a 1) (𝟙 M) := by
  let D := Unoriented.BordismB.cylinderDiffeomorph M
  let J₀ : Icc (0 : ℝ) 1 × M.carrier → (Fin r → ℝ) × ℝ := fun q => (a q.1 q.2, q.1)
  have hc : ContMDiff ((𝓡∂ 1).prod (𝓡 k)) 𝓘(ℝ) ∞ fun q : Icc (0 : ℝ) 1 × M.carrier => (q.1 : ℝ) :=
    contMDiff_subtypeVal_Icc.comp contMDiff_fst
  have hJ₀ : ContMDiff ((𝓡∂ 1).prod (𝓡 k)) 𝓘(ℝ, (Fin r → ℝ) × ℝ) ∞ J₀ :=
    (ha.comp (hc.prodMk contMDiff_snd)).prodMk_space hc
  have hJ₀i : Injective J₀ := fun q q' h => by
    have h1 : q.1 = q'.1 := Subtype.ext (congrArg (fun z : (Fin r → ℝ) × ℝ => z.2) h)
    have h2 : a q.1 q.2 = a q'.1 q'.2 := congrArg (fun z : (Fin r → ℝ) × ℝ => z.1) h
    exact Prod.ext h1 (hi _ q.1.2 (h2.trans (by rw [h1])))
  have hJ₀d : ∀ q, Injective (mfderiv ((𝓡∂ 1).prod (𝓡 k)) 𝓘(ℝ, (Fin r → ℝ) × ℝ) J₀ q) := fun q =>
    injective_mfderiv_of_level (c := Subtype.val) (hJ₀.mdifferentiableAt (by simp))
      ((contMDiff_subtypeVal_Icc (n := 1)).mdifferentiableAt one_ne_zero) (fun _ => rfl)
      (Manifold.injective_mfderiv_subtypeVal_Icc _) (hd _ q.1.2 q.2)
  refine ⟨Unoriented.BordismB.cylinder M, J₀ ∘ D, ⟨⟨hJ₀.comp D.contMDiff, hJ₀i.comp D.injective,
    fun x => ?_⟩, ?_, fun x => ?_, fun x => ?_⟩, rfl⟩
  · rw [mfderiv_comp x (hJ₀.mdifferentiableAt (by simp)) (D.contMDiff.mdifferentiableAt (by simp))]
    exact (hJ₀d _).comp (D.mfderivToContinuousLinearEquiv (by simp) x).injective
  · rw [show range (J₀ ∘ D) = range J₀ from
      Surjective.range_comp (f := D) (fun q => ⟨D.symm q, D.apply_symm_apply q⟩) J₀]
    refine Set.ext fun y => ⟨?_, fun ⟨h, h'⟩ => ?_⟩
    · rintro ⟨q, rfl⟩
      exact ⟨(hT _ q.1.2 _).2 ⟨q.2, rfl⟩, q.1.2⟩
    · obtain ⟨x, hx⟩ := (hT _ h' _).1 h
      exact ⟨(⟨y.2, h'⟩, x), Prod.ext hx rfl⟩
  · have h : D ((Unoriented.BordismB.cylinder M).inEnd x) = (0, x) := by
      refine Prod.ext (Subtype.ext ?_) rfl
      exact (BordismB.cylinderInCollar_fst_eq_zero_iff _).2 (by simp)
    show J₀ (D _) = _
    simp [h, J₀]
  · have h : D ((Unoriented.BordismB.cylinder M).outEnd x) = (1, x) := by
      refine Prod.ext (Subtype.ext ?_) rfl
      exact (BordismB.cylinderOutCollar_fst_eq_one_iff _).2 (by simp)
    show J₀ (D _) = _
    simp [h, J₀]

end HigherBord
