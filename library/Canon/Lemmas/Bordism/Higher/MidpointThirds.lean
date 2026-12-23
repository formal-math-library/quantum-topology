import Canon.Lemmas.Bordism.Higher.FibreFamily
import Canon.Lemmas.Bordism.Higher.MidpointFunctor
import Canon.Lemmas.FurtherNotions.BordismComparison.Ends

/-!
# Fibres over midpoints and slabs between thirds

Calaque and Scheimbauer send an object of the bordisms cut along one direction to its fibre over
the midpoint of its interval, and an arrow with the intervals `[a₀, b₀]` and `[a₁, b₁]` to its part
between the heights `(2a₀ + b₀) / 3` and `(a₁ + 2b₁) / 3`, whose ends the Morse lemma identifies
with the fibres over the midpoints. This is the class of the part between the midpoints.

## Main definitions

* `HigherBord.PBordGamma.IsFibreFamily q u v T`: the maps `T t` embed a closed manifold as the
  fibres over the heights `t` between `u` and `v`, as the Morse lemma says.

## Main results

* `HigherBord.isMidpointFibreFunctor_iff_thirds`: a functor reads off fibres and slabs between
  midpoints if and only if it has the values of the source.
-/

open Set Function CategoryTheory Opposite Simplicial HigherCat
open scoped Manifold ContDiff

namespace HigherBord

open Unoriented.BordismB (ClosedManifold)
open FurtherNotions.BordismComparison

variable {k : ℕ} {M N : ClosedManifold k} {K : (Fin (1 + 0) → SimplexCategory)ᵒᵖ}
  {q : (((PBordGamma (1 + k) (1 + 0)).obj (1 : ℕ)).obj K) _⦋0⦌}

/-- The maps `T t` embed the closed manifold `M` as the fibres of the vertex `q` over the heights
`t` between `u` and `v`, and depend smoothly on `t`. The Morse lemma gives such maps if there are no
critical values between `u` and `v`: its diffeomorphism of the fibre over `u` with the one over `v`
takes `T u x` to `T v x`. -/
def PBordGamma.IsFibreFamily (q : (((PBordGamma (1 + k) (1 + 0)).obj (1 : ℕ)).obj K) _⦋0⦌) (u v : ℝ)
    (T : ℝ → M.carrier → TotalInf (1 + 0) 0) : Prop :=
  ∃ (r : ℕ) (e : ℝ → M.carrier → Fin r → ℝ),
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 k)) 𝓘(ℝ, Fin r → ℝ) ∞ (fun y : ℝ × M.carrier => e y.1 y.2) ∧
    ∀ t ∈ Icc u v, Injective (e t) ∧
      (∀ x, Injective (mfderiv (𝓡 k) 𝓘(ℝ, Fin r → ℝ) (e t) x)) ∧
      (∀ x, T t x = Total.toInf (e t x, (fun _ => t), ExtSimplex.vertex 0)) ∧
      range (T t) = PBordGamma.total q 0 ∩ {y | y.2.1 0 = t}

namespace PBordGamma.IsFibreFamily

variable {u v : ℝ} {T : ℝ → M.carrier → TotalInf (1 + 0) 0}

/-- The maps of a family of fibres are given by their components in `ℝ^∞`. -/
theorem eq_atHeight (h : IsFibreFamily q u v T) {t : ℝ} (ht : t ∈ Icc u v) :
    T t = atHeight (fun x => (T t x).1) t := by
  obtain ⟨r, e, -, h⟩ := h
  funext x
  rw [atHeight, (h t ht).2.2.1]
  rfl

/-- The fibres of a family of fibres. -/
theorem isStablyPlaced (h : IsFibreFamily q u v T) {t : ℝ} (ht : t ∈ Icc u v) :
    IsStablyPlaced (levelFibre t (ExtSimplex.vertex 0) (PBordGamma.total q 0))
      fun x => (T t x).1 := by
  have h0 := h.eq_atHeight ht
  obtain ⟨r, e, he, h⟩ := h
  obtain ⟨hi, hd, hT, hr⟩ := h t ht
  refine ⟨r, e t, ⟨he.comp (contMDiff_const.prodMk contMDiff_id), hi, hd⟩, fun x => ?_,
    Subset.antisymm (range_subset_iff.2 fun x => ?_) fun w hw => ?_⟩
  · exact (congrArg Prod.fst (hT x)).symm
  · have h1 := (hr.subset (mem_range_self x)).1
    rw [h0] at h1
    exact h1
  · obtain ⟨x, hx⟩ := hr.superset (And.intro hw rfl :)
    exact ⟨x, congrArg Prod.fst hx⟩

/-- A family of fibres sweeps out a cylinder. -/
theorem isStableSlab (h : IsFibreFamily q u v T) (huv : u ≤ v) :
    IsStableSlab (heightSlab u v (ExtSimplex.vertex 0) (PBordGamma.total q 0))
      (fun x => (T u x).1) (fun x => (T v x).1) (𝟙 M) := by
  obtain ⟨r, e, he, h⟩ := h
  let a : ℝ → M.carrier → Fin r → ℝ := fun t => e ((v - u) * t + u)
  have hI : ∀ t ∈ Icc (0 : ℝ) 1, (v - u) * t + u ∈ Icc u v := fun t ht =>
    ⟨by nlinarith [mul_nonneg (sub_nonneg.2 huv) ht.1],
      by nlinarith [mul_nonneg (sub_nonneg.2 huv) (sub_nonneg.2 ht.2)]⟩
  have hs : ContDiff ℝ ∞ fun t : ℝ => (v - u) * t + u := by fun_prop
  have ha : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 k)) 𝓘(ℝ, Fin r → ℝ) ∞
      fun y : ℝ × M.carrier => a y.1 y.2 :=
    he.comp ((hs.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  have h1 := isSlab_isotopy (T := {y | y.1 ∈ range (a y.2)}) ha (fun t ht => (h _ (hI t ht)).1)
    (fun t ht => (h _ (hI t ht)).2.1) fun _ _ _ => Iff.rfl
  have hT : ∀ t ∈ Icc u v, ∀ x, extendZero r (e t x) = (T t x).1 := fun t ht x =>
    (congrArg Prod.fst ((h t ht).2.2.1 x)).symm
  refine ⟨r, _, _, _, h1, Set.ext fun y => ⟨?_, fun ⟨hy, hy'⟩ => ?_⟩, fun x => ?_, fun x => ?_⟩
  · rintro ⟨z, ⟨⟨x, hx⟩, hz⟩, rfl⟩
    have h2 := ((h _ (hI z.2 hz)).2.2.2.subset (mem_range_self x)).1
    rw [(h _ (hI z.2 hz)).2.2.1] at h2
    refine ⟨?_, hz⟩
    show (extendZero r z.1, _, _) ∈ PBordGamma.total q 0
    rw [← hx]
    exact h2
  · obtain ⟨x, hx⟩ := (h _ (hI y.2 hy')).2.2.2.superset (And.intro hy rfl :)
    exact ⟨(a y.2 x, y.2), ⟨⟨x, rfl⟩, hy'⟩,
      Prod.ext ((hT _ (hI y.2 hy') x).trans (congrArg Prod.fst hx)) rfl⟩
  · show extendZero r (e ((v - u) * 0 + u) x) = _
    rw [mul_zero, zero_add]
    exact hT u (left_mem_Icc.2 huv) x
  · show extendZero r (e ((v - u) * 1 + u) x) = _
    rw [mul_one, sub_add_cancel]
    exact hT v (right_mem_Icc.2 huv) x

end PBordGamma.IsFibreFamily

/-- **The Morse lemma**: over heights inside an interval the fibres form a family that contains any
given embedding of one of them. -/
theorem PBordGamma.exists_isFibreFamily (j : Fin ((K.unop 0).len + 1)) {u v c : ℝ} (huv : Icc u v ⊆
    Ioo ((PBordGamma.intervals q 0).a j (ExtSimplex.vertex 0))
      ((PBordGamma.intervals q 0).b j (ExtSimplex.vertex 0))) (hc : c ∈ Icc u v)
    {i : M.carrier → ℕ → ℝ}
    (hi : IsStablyPlaced (levelFibre c (ExtSimplex.vertex 0) (PBordGamma.total q 0)) i) :
    ∃ T, PBordGamma.IsFibreFamily q u v T ∧ T c = atHeight i c := by
  obtain ⟨r, hr⟩ := q.2.1
  obtain ⟨σ, hI, hM⟩ := hr 0
  have hI' : σ.I = PBordGamma.intervals q := hI
  have hM' : Total.toInf '' σ.M = PBordGamma.total q 0 := hM
  rw [← hI'] at huv
  rw [← hM'] at hi
  obtain ⟨e, he, hec, h⟩ := σ.exists_fibreFamily j huv hc hi
  refine ⟨fun t x => Total.toInf (e t x, (fun _ => t), ExtSimplex.vertex 0), ⟨r, e, he,
    fun t ht => ⟨(h t ht).1.2.1, (h t ht).1.2.2, fun _ => rfl, ?_⟩⟩,
    funext fun x => Prod.ext (hec x) rfl⟩
  rw [← hM']
  refine Subset.antisymm
    (range_subset_iff.2 fun x => ⟨(h t ht).2.subset (mem_range_self x), rfl⟩) ?_
  rintro _ ⟨⟨x, hx, rfl⟩, hxt⟩
  have hx1 : x = (x.1, (fun _ => t), ExtSimplex.vertex 0) := Prod.ext rfl (Prod.ext (funext fun i =>
    (congrArg x.2.1 (Subsingleton.elim (α := Fin 1) i 0)).trans hxt) (ExtSimplex.eq_vertex_zero _))
  have hw : extendZero r x.1 ∈ levelFibre t (ExtSimplex.vertex 0) (Total.toInf '' σ.M) :=
    ⟨x, hx, congrArg Total.toInf hx1⟩
  obtain ⟨y, hy⟩ := (h t ht).2.superset hw
  exact ⟨y, (congrArg (fun w => Total.toInf (w, (fun _ => t), ExtSimplex.vertex 0)) hy).trans
    (congrArg Total.toInf hx1.symm)⟩

variable {a : ((OneBord k).zeroSlice _⦋1⦌) _⦋0⦌}

/-- The class of the part of an arrow between its midpoints is that of its part between two other
cuts, if families of fibres identify the ends. -/
theorem OneBord.exists_isSlabClass_and_isEmbeddedBordism {u v : ℝ}
    (hu : (PBordGamma.intervals a 0).a 0 (ExtSimplex.vertex 0) < u)
    (hu' : u ≤ PBordGamma.midpoint a 0 0) (hv : PBordGamma.midpoint a 0 (Fin.last _) ≤ v)
    (hv' : v < (PBordGamma.intervals a 0).b (Fin.last _) (ExtSimplex.vertex 0)) (huv : u < v)
    {T : ℝ → M.carrier → TotalInf 1 0}
    (h : PBordGamma.IsFibreFamily a u (PBordGamma.midpoint a 0 0) T)
    {T' : ℝ → N.carrier → TotalInf 1 0}
    (h' : PBordGamma.IsFibreFamily a (PBordGamma.midpoint a 0 (Fin.last _)) v T') :
    ∃ f : M ⟶ N, OneBord.IsSlabClass a (T (PBordGamma.midpoint a 0 0))
        (T' (PBordGamma.midpoint a 0 (Fin.last _))) f ∧
      ∃ (W : Unoriented.BordismB M N) (J : W.carrier → TotalInf 1 0),
        PBordGamma.IsEmbeddedBordism a 0 u v W J ∧ J ∘ W.inEnd = T u ∧ J ∘ W.outEnd = T' v ∧
          f = Unoriented.BordismB.Hom.mk W := by
  have hm₀ := right_mem_Icc.2 hu'
  have hm₁ := left_mem_Icc.2 hv
  have hi := h.isStablyPlaced hm₀
  have hi' := h'.isStablyPlaced hm₁
  obtain ⟨f, hf⟩ := (OneBord.tuple a).exists_midSlab 0 (Fin.last _) (ExtSimplex.vertex 0) hi hi'
  refine ⟨f, ?_, ?_⟩
  · rw [h.eq_atHeight hm₀, h'.eq_atHeight hm₁]
    exact hf.isSlabClass hi hi'
  · have hu₀ := h.isStablyPlaced (left_mem_Icc.2 hu')
    have hv₁ := h'.isStablyPlaced (right_mem_Icc.2 hv)
    have hcu := h.isStableSlab hu'
    have hcv := h'.isStableSlab hv
    obtain ⟨r, hr⟩ := (OneBord.tuple a).2.1
    obtain ⟨σ, hI, hM⟩ := hr 0
    have hM' : Total.toInf '' σ.M = PBordGamma.total a 0 := hM
    have hI' : σ.I = PBordGamma.intervals a := hI
    have hf' : IsStableSlab (heightSlab (PBordGamma.midpoint a 0 0)
      (PBordGamma.midpoint a 0 (Fin.last _)) (ExtSimplex.vertex 0) (PBordGamma.total a 0))
      (fun x => (T (PBordGamma.midpoint a 0 0) x).1)
      (fun x => (T' (PBordGamma.midpoint a 0 (Fin.last _)) x).1) f := hf
    rw [← hM'] at hi hi' hu₀ hv₁ hcu hcv hf'
    have k₀ := (OneBord.tuple a).midHeight_mem_Ioo 0 (ExtSimplex.vertex 0)
    have k₁ := (OneBord.tuple a).midHeight_mem_Ioo (Fin.last _) (ExtSimplex.vertex 0)
    have hcut₀ : (PBordGamma.intervals a 0).IsCut u (ExtSimplex.vertex 0) :=
      ⟨0, hu.le, hu'.trans k₀.2.le⟩
    have hcut₁ : (PBordGamma.intervals a 0).IsCut v (ExtSimplex.vertex 0) :=
      ⟨Fin.last _, k₁.1.le.trans hv, hv'.le⟩
    have h1 := σ.heightSlab_comp (ExtSimplex.vertex 0) hu' PBordGamma.midpoint_zero_le_last
      (by rwa [hI']) (by rw [hI']; exact hv.trans_lt hv') (by rwa [hI']) (i := 0)
      (by rw [hI']; exact k₀.1) (by rw [hI']; exact k₀.2)
      (by rw [hI']; exact ⟨Fin.last _, k₁.1.le, k₁.2.le⟩) hu₀ hi hi' hcu hf'
    have h2 := σ.heightSlab_comp (ExtSimplex.vertex 0)
      (hu'.trans PBordGamma.midpoint_zero_le_last) hv (by rwa [hI']) (by rwa [hI']) (by rwa [hI'])
      (i := Fin.last _) (by rw [hI']; exact k₁.1) (by rw [hI']; exact k₁.2) (by rwa [hI'])
      hu₀ hi' hv₁ h1 hcv
    rw [Category.id_comp, Category.comp_id, hM'] at h2
    rw [hM'] at hu₀ hv₁
    rw [h.eq_atHeight (left_mem_Icc.2 hu'), h'.eq_atHeight (right_mem_Icc.2 hv)]
    exact h2.exists_isEmbeddedBordism ⟨huv, 0, Fin.last _, Fin.zero_le _,
      PBordGamma.mem_cutInterval_of_mem_Ioo ⟨hu, hu'.trans_lt k₀.2⟩,
      PBordGamma.mem_cutInterval_of_mem_Ioo ⟨k₁.1.trans_le hv, hv'⟩⟩ hu₀ hv₁

/-- A closed manifold embedded as the fibre over a height is embedded in `ℝ^∞`. -/
theorem isStablyPlaced_of_range_eq {S : Set (TotalInf 1 0)} {c : ℝ} {i : M.carrier → TotalInf 1 0}
    {r : ℕ} {e : M.carrier → (Fin r → ℝ) × (Fin 1 → ℝ)}
    (he : ContMDiff (𝓡 k) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) ∞ e) (hi : Injective e)
    (hd : ∀ x, Injective (mfderiv (𝓡 k) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) e x))
    (h : ∀ x, i x = Total.toInf ((e x).1, (e x).2, ExtSimplex.vertex 0))
    (hr : range i = S ∩ {y | y.2.1 0 = c}) :
    IsStablyPlaced (levelFibre c (ExtSimplex.vertex 0) S) (fun x => (i x).1) ∧
      atHeight (fun x => (i x).1) c = i := by
  have hc : ∀ x, (e x).2 = fun _ => c := fun x => funext fun j => by
    have h1 : (i x).2.1 0 = c := (hr.subset (mem_range_self x)).2
    rw [h] at h1
    rw [Subsingleton.elim j 0]
    exact h1
  have hat : atHeight (fun x => (i x).1) c = i := funext fun x => by
    rw [atHeight, h, ← hc x]
    rfl
  have hs : ContMDiff (𝓡 k) 𝓘(ℝ, Fin r → ℝ) ∞ fun x => (e x).1 :=
    contDiff_fst.contMDiff.comp he
  have hg : ContDiff ℝ ∞ fun w : Fin r → ℝ => (w, fun _ : Fin 1 => c) := by fun_prop
  have hge : ∀ x, ((e x).1, fun _ : Fin 1 => c) = e x := fun x => Prod.ext rfl (hc x).symm
  refine ⟨⟨r, _, ⟨hs, fun x y hxy => hi ?_, fun x =>
    injective_mfderiv_of_comp_eq hs hg hge (hd x)⟩, fun x => (congrArg Prod.fst (h x)).symm,
    Subset.antisymm (range_subset_iff.2 fun x => ?_) fun w hw => ?_⟩, hat⟩
  · rw [← hge x, ← hge y]
    exact congrArg (fun w => (w, fun _ : Fin 1 => c)) hxy
  · have h1 := (hr.subset (mem_range_self x)).1
    rw [← hat] at h1
    exact h1
  · obtain ⟨x, hx⟩ := hr.superset (And.intro hw rfl :)
    exact ⟨x, congrArg Prod.fst hx⟩

namespace OneBord.IsSlabClass

variable {i : M.carrier → TotalInf 1 0} {i' : N.carrier → TotalInf 1 0} {f f' : M ⟶ N}

/-- The ends of a slab are embedded as the fibres over the midpoints. -/
theorem isStablyPlaced (h : OneBord.IsSlabClass a i i' f) :
    (IsStablyPlaced (levelFibre (PBordGamma.midpoint a 0 0) (ExtSimplex.vertex 0)
        (PBordGamma.total a 0)) (fun x => (i x).1) ∧
      atHeight (fun x => (i x).1) (PBordGamma.midpoint a 0 0) = i) ∧
    IsStablyPlaced (levelFibre (PBordGamma.midpoint a 0 (Fin.last _)) (ExtSimplex.vertex 0)
        (PBordGamma.total a 0)) (fun x => (i' x).1) ∧
      atHeight (fun x => (i' x).1) (PBordGamma.midpoint a 0 (Fin.last _)) = i' := by
  by_cases hm : PBordGamma.midpoint a 0 0 = PBordGamma.midpoint a 0 (Fin.last _)
  · obtain ⟨⟨r, e, he, hei, hed, hie, hr⟩, φ, hφ, -⟩ := h.2 hm
    have hi' : i' = i ∘ φ.symm := funext fun y => by
      rw [← hφ, comp_apply, comp_apply, φ.apply_symm_apply]
    refine ⟨isStablyPlaced_of_range_eq he hei hed hie hr, isStablyPlaced_of_range_eq
      (e := e ∘ φ.symm) (he.comp φ.symm.contMDiff) (hei.comp φ.symm.injective) (fun x => ?_)
      (fun x => by rw [hi']; exact hie _) ?_⟩
    · rw [mfderiv_comp x (he.mdifferentiableAt (by simp))
        (φ.symm.contMDiff.mdifferentiableAt (by simp))]
      exact (hed _).comp (φ.symm.mfderivToContinuousLinearEquiv (by simp) x).injective
    · rw [hi', ← hm]
      exact (φ.symm.surjective.range_comp i).trans hr
  · obtain ⟨W, J, ⟨-, r, J₀, hs, hinj, hd, hJ, -, hr, hr'⟩, rfl, rfl, -⟩ := h.1 hm
    refine ⟨isStablyPlaced_of_range_eq (hs.comp (contMDiff_inEnd W)) (hinj.comp (injective_inEnd W))
      (fun x => ?_) (fun x => hJ _) hr, isStablyPlaced_of_range_eq (hs.comp (contMDiff_outEnd W))
      (hinj.comp (injective_outEnd W)) (fun x => ?_) (fun x => hJ _) hr'⟩
    · rw [mfderiv_comp x (hs.mdifferentiableAt (by simp))
        ((contMDiff_inEnd W).mdifferentiableAt (by simp))]
      exact (hd _).comp (injective_mfderiv_inEnd W x)
    · rw [mfderiv_comp x (hs.mdifferentiableAt (by simp))
        ((contMDiff_outEnd W).mdifferentiableAt (by simp))]
      exact (hd _).comp (injective_mfderiv_outEnd W x)

/-- The class of a slab is determined. -/
theorem unique (h : OneBord.IsSlabClass a i i' f) (h' : OneBord.IsSlabClass a i i' f') :
    f = f' := by
  by_cases hm : PBordGamma.midpoint a 0 0 = PBordGamma.midpoint a 0 (Fin.last _)
  · obtain ⟨hi, φ, hφ, rfl⟩ := h.2 hm
    obtain ⟨-, φ', hφ', rfl⟩ := h'.2 hm
    have hi' : Injective i' := by
      rw [show i' = i ∘ φ.symm from funext fun y => by
        rw [← hφ, comp_apply, comp_apply, φ.apply_symm_apply]]
      exact hi.injective.comp φ.symm.injective
    rw [show φ = φ' from Diffeomorph.ext fun x => hi' (congrFun (hφ.trans hφ'.symm) x)]
  · obtain ⟨W, J, hJ, hin, hout, rfl⟩ := h.1 hm
    obtain ⟨W', J', hJ', hin', hout', rfl⟩ := h'.1 hm
    exact hJ.mk_eq hJ' (hin.trans hin'.symm) (hout.trans hout'.symm)

end OneBord.IsSlabClass

/-- **The class of the slab of an arrow is the value of the source's functor**: the class of its
part between the heights `(2a₀ + b₀) / 3` and `(a₁ + 2b₁) / 3`, whose ends the Morse lemma
identifies with the fibres over the midpoints of the intervals `[a₀, b₀]` and `[a₁, b₁]`. -/
theorem OneBord.isSlabClass_iff_thirds {a₀ b₀ a₁ b₁ : ℝ}
    (ha₀ : (PBordGamma.intervals a 0).a 0 (ExtSimplex.vertex 0) = a₀)
    (hb₀ : (PBordGamma.intervals a 0).b 0 (ExtSimplex.vertex 0) = b₀)
    (ha₁ : (PBordGamma.intervals a 0).a 1 (ExtSimplex.vertex 0) = a₁)
    (hb₁ : (PBordGamma.intervals a 0).b 1 (ExtSimplex.vertex 0) = b₁)
    {i : M.carrier → TotalInf 1 0} {i' : N.carrier → TotalInf 1 0} {f : M ⟶ N} :
    OneBord.IsSlabClass a i i' f ↔
      ∃ (W : Unoriented.BordismB M N) (J : W.carrier → TotalInf 1 0)
        (T : ℝ → M.carrier → TotalInf 1 0) (T' : ℝ → N.carrier → TotalInf 1 0),
        PBordGamma.IsEmbeddedBordism a 0 ((2 * a₀ + b₀) / 3) ((a₁ + 2 * b₁) / 3) W J ∧
        PBordGamma.IsFibreFamily a ((2 * a₀ + b₀) / 3) ((a₀ + b₀) / 2) T ∧
        PBordGamma.IsFibreFamily a ((a₁ + b₁) / 2) ((a₁ + 2 * b₁) / 3) T' ∧
        J ∘ W.inEnd = T ((2 * a₀ + b₀) / 3) ∧ i = T ((a₀ + b₀) / 2) ∧
        i' = T' ((a₁ + b₁) / 2) ∧ J ∘ W.outEnd = T' ((a₁ + 2 * b₁) / 3) ∧
        f = Unoriented.BordismB.Hom.mk W := by
  have h₀ := (PBordGamma.intervals a 0).lt 0 (ExtSimplex.vertex 0)
  have h₁ := (PBordGamma.intervals a 0).lt 1 (ExtSimplex.vertex 0)
  have ha := (PBordGamma.intervals a 0).a_mono 0 1 (Fin.zero_le _) (ExtSimplex.vertex 0)
  have hb := (PBordGamma.intervals a 0).b_mono 0 1 (Fin.zero_le _) (ExtSimplex.vertex 0)
  rw [ha₀, hb₀] at h₀
  rw [ha₁, hb₁] at h₁
  rw [ha₀, ha₁] at ha
  rw [hb₀, hb₁] at hb
  have hm₀ : PBordGamma.midpoint a 0 0 = (a₀ + b₀) / 2 := by rw [← ha₀, ← hb₀]; rfl
  have hm₁ : PBordGamma.midpoint a 0 (Fin.last _) = (a₁ + b₁) / 2 := by rw [← ha₁, ← hb₁]; rfl
  have key {T : ℝ → M.carrier → TotalInf 1 0} {T' : ℝ → N.carrier → TotalInf 1 0} :=
    OneBord.exists_isSlabClass_and_isEmbeddedBordism (T := T) (T' := T') (a := a)
    (u := (2 * a₀ + b₀) / 3) (v := (a₁ + 2 * b₁) / 3) (by rw [ha₀]; linarith)
    (by rw [hm₀]; linarith) (by rw [hm₁]; linarith) (hb₁.symm ▸ by linarith) (by linarith)
  rw [hm₀, hm₁] at key
  constructor
  · intro h
    obtain ⟨⟨hi, hic⟩, hi', hic'⟩ := h.isStablyPlaced
    rw [hm₀] at hi hic
    rw [hm₁] at hi' hic'
    obtain ⟨T, hT, hTi⟩ := PBordGamma.exists_isFibreFamily (q := a) 0 (u := (2 * a₀ + b₀) / 3)
      (v := (a₀ + b₀) / 2) (by
        rw [ha₀, hb₀]
        exact fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) (by constructor <;> linarith) hi
    obtain ⟨T', hT', hTi'⟩ := PBordGamma.exists_isFibreFamily (q := a) 1 (u := (a₁ + b₁) / 2)
      (v := (a₁ + 2 * b₁) / 3) (by
        rw [ha₁, hb₁]
        exact fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (by constructor <;> linarith) hi'
    obtain ⟨f', hf', W, J, hJ, hin, hout, rfl⟩ := key hT hT'
    rw [hTi, hic, hTi', hic'] at hf'
    exact ⟨W, J, T, T', hJ, hT, hT', hin, hic.symm.trans hTi.symm, hic'.symm.trans hTi'.symm, hout,
      h.unique hf'⟩
  · rintro ⟨W, J, T, T', hJ, hT, hT', hin, rfl, rfl, hout, rfl⟩
    obtain ⟨f', hf', W', J', hJ', hin', hout', rfl⟩ := key hT hT'
    rwa [hJ.mk_eq hJ' (hin.trans hin'.symm) (hout.trans hout'.symm)]

/-- **The functor that reads off fibres and slabs is the functor of the source.** It sends an object
to its fibre over the midpoint of its interval, and an arrow `a` with the intervals `[a₀, b₀]` and
`[a₁, b₁]` to the class of its part `W` between the heights `(2a₀ + b₀) / 3` and `(a₁ + 2b₁) / 3`,
whose ends the Morse lemma identifies with the fibres over the midpoints of the two intervals. -/
theorem isMidpointFibreFunctor_iff_thirds {F : hoCat (OneBord k) ⥤ ClosedManifold k} :
    IsMidpointFibreFunctor k F ↔
      ∃ j : ∀ x : (OneBord k).Obj, (F.obj (hoCat.mk x)).carrier → TotalInf 1 0,
        (∀ x, @PBordGamma.IsEmbeddedClosedManifold k 0 _ x (F.obj (hoCat.mk x)) (j x)) ∧
        ∀ (a : ((OneBord k).zeroSlice _⦋1⦌) _⦋0⦌) (a₀ b₀ a₁ b₁ : ℝ),
          (PBordGamma.intervals a 0).a 0 (ExtSimplex.vertex 0) = a₀ →
          (PBordGamma.intervals a 0).b 0 (ExtSimplex.vertex 0) = b₀ →
          (PBordGamma.intervals a 0).a 1 (ExtSimplex.vertex 0) = a₁ →
          (PBordGamma.intervals a 0).b 1 (ExtSimplex.vertex 0) = b₁ →
          ∃ (W : Unoriented.BordismB _ _) (J : W.carrier → TotalInf 1 0) (T T' : ℝ → _),
            PBordGamma.IsEmbeddedBordism a 0 ((2 * a₀ + b₀) / 3) ((a₁ + 2 * b₁) / 3) W J ∧
            PBordGamma.IsFibreFamily a ((2 * a₀ + b₀) / 3) ((a₀ + b₀) / 2) T ∧
            PBordGamma.IsFibreFamily a ((a₁ + b₁) / 2) ((a₁ + 2 * b₁) / 3) T' ∧
            J ∘ W.inEnd = T ((2 * a₀ + b₀) / 3) ∧ j (OneBord.source a) = T ((a₀ + b₀) / 2) ∧
            j (OneBord.target a) = T' ((a₁ + b₁) / 2) ∧ J ∘ W.outEnd = T' ((a₁ + 2 * b₁) / 3) ∧
            F.map (OneBord.arrowClass a) = Unoriented.BordismB.Hom.mk W := by
  refine exists_congr fun j => and_congr_right fun _ => forall_congr' fun a => ?_
  exact ⟨fun h a₀ b₀ a₁ b₁ h1 h2 h3 h4 => (OneBord.isSlabClass_iff_thirds h1 h2 h3 h4).1 h,
    fun h => (OneBord.isSlabClass_iff_thirds rfl rfl rfl rfl).2 (h _ _ _ _ rfl rfl rfl rfl)⟩

end HigherBord
