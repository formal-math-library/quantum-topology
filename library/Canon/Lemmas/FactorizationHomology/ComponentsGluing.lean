import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.FiberBundle.Trivialization
import Mathlib.Topology.LocallyConstant.Basic
import Canon.FactorizationHomology.Excision
import Canon.Lemmas.FactorizationHomology.Clopen
import Canon.Lemmas.FactorizationHomology.Components

/-!
# Connected components and collar-gluings

The functor of connected components of manifolds, for a collar-gluing `f : M → [-1, 1]`,
turns the diagram of the open submanifolds `f ⁻¹' U`, for `U` a disc-like
open subset of `[-1, 1]` with finitary preimage, into a diagram of sets whose colimit is the set
of connected components of `M`: the components of `M` are obtained from the components of the two
pieces `f ⁻¹' [-1, 1)` and `f ⁻¹' (-1, 1]` by identifying those that meet in the collar.

## Main definitions and results

* `FactorizationHomology.IsFinitaryManifold.exists_isOpen_isPreconnected`: every point of a
  finitary manifold has a connected open neighbourhood.
* `FactorizationHomology.IsExcisive.exists_isCollarInterval_of_isDiscLike`: a point of a
  disc-like set with finitary preimage lies in a basic interval with finitary preimage.
* `FactorizationHomology.IsCollarGluing.exists_Ioo_isFinitaryManifold`: over a small interval
  about a point of `(-1, 1)` a collar-gluing is a product with the level set over `0`.
* `FactorizationHomology.nonempty_isColimit_components_preimageCocone`: the components of `M`
  are the colimit of the components of the preimages of the disc-like sets.
-/

universe u

open CategoryTheory Topology Set TopologicalSpace

namespace FactorizationHomology

variable {n : ℕ}

/-- Every point of a finitary manifold has a connected open neighbourhood: a member of the
cover, which is a copy of `ℝ^n`. -/
theorem IsFinitaryManifold.exists_isOpen_isPreconnected {M : Type u} [TopologicalSpace M]
    (h : IsFinitaryManifold n M) (x : M) : ∃ N : Set M, IsOpen N ∧ x ∈ N ∧ IsPreconnected N := by
  obtain ⟨-, m, U, hU, hint⟩ := h
  have hx : x ∈ (⨆ i, U i : Opens M) := hU ▸ Opens.mem_top x
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hx
  have hset : (⋂ j ∈ ({i} : Finset (Fin m)), (U j : Set M)) = U i := by simp
  obtain ⟨φ⟩ := hint {i} (Finset.singleton_nonempty i) ⟨x, by rw [hset]; exact hi⟩
  have : ConnectedSpace (⋂ j ∈ ({i} : Finset (Fin m)), (U j : Set M) : Set M) :=
    φ.symm.surjective.connectedSpace φ.symm.continuous
  refine ⟨U i, (U i).isOpen, hi, ?_⟩
  rw [← hset]
  exact isPreconnected_iff_preconnectedSpace.2 inferInstance

namespace IsExcisive

/-- A basic open subinterval of `[-1, 1]` is disc-like. -/
theorem isDiscLike_of_isCollarInterval {I : Set ℝ} (hI : IsCollarInterval I) : IsDiscLike I :=
  ⟨1, fun _ => I, fun _ => hI, fun i j hij => (hij (Subsingleton.elim i j)).elim,
    (iUnion_const I).symm⟩

/-- A basic open subinterval of `[-1, 1]` lies in `[-1, 1)` or in `(-1, 1]`. -/
theorem subset_Ico_or_subset_Ioc_of_isCollarInterval {I : Set ℝ} (hI : IsCollarInterval I) :
    I ⊆ Ico (-1 : ℝ) 1 ∨ I ⊆ Ioc (-1 : ℝ) 1 := by
  rcases hI with ⟨a, -, ha, rfl⟩ | ⟨a, b, ha, -, hb, rfl⟩ | ⟨b, hb, -, rfl⟩
  · exact Or.inl fun x hx => ⟨hx.1, hx.2.trans_le ha⟩
  · exact Or.inl fun x hx => ⟨ha.trans hx.1.le, hx.2.trans_le hb⟩
  · exact Or.inr fun x hx => ⟨hb.trans_lt hx.1, hx.2⟩

/-- The preimage of a basic open subinterval of `[-1, 1]` under a continuous function with
values in `[-1, 1]` is open. -/
theorem isOpen_preimage_of_isCollarInterval {M : Type u} [TopologicalSpace M] {f : C(M, ℝ)}
    (hf : ∀ x, f x ∈ Icc (-1 : ℝ) 1) {I : Set ℝ} (hI : IsCollarInterval I) :
    IsOpen (f ⁻¹' I) := by
  rcases hI with ⟨a, -, -, rfl⟩ | ⟨a, b, -, -, -, rfl⟩ | ⟨b, -, -, rfl⟩
  · have : f ⁻¹' Ico (-1 : ℝ) a = f ⁻¹' Iio a := by
      ext x
      simp only [mem_preimage, mem_Ico, mem_Iio, and_iff_right_iff_imp]
      exact fun _ => (hf x).1
    rw [this]
    exact isOpen_Iio.preimage f.continuous
  · exact isOpen_Ioo.preimage f.continuous
  · have : f ⁻¹' Ioc b (1 : ℝ) = f ⁻¹' Ioi b := by
      ext x
      simp only [mem_preimage, mem_Ioc, mem_Ioi, and_iff_left_iff_imp]
      exact fun _ => (hf x).2
    rw [this]
    exact isOpen_Ioi.preimage f.continuous

/-- A point of a disc-like set whose preimage is a finitary manifold lies in a basic interval
inside the set whose preimage is a finitary manifold: the preimage of the interval is open and
closed in the preimage of the set. -/
theorem exists_isCollarInterval_of_isDiscLike {M : Type u} [TopologicalSpace M] {f : C(M, ℝ)}
    (hf : ∀ x, f x ∈ Icc (-1 : ℝ) 1) {U : Set ℝ} (hU : IsDiscLike U)
    (hfin : IsFinitaryManifold n (f ⁻¹' U)) {t : ℝ} (ht : t ∈ U) :
    ∃ I, IsCollarInterval I ∧ t ∈ I ∧ I ⊆ U ∧ IsFinitaryManifold n (f ⁻¹' I) := by
  obtain ⟨k, I, hI, hdisj, rfl⟩ := hU
  obtain ⟨i, hi⟩ := mem_iUnion.1 ht
  refine ⟨I i, hI i, hi, subset_iUnion I i, ?_⟩
  have hAB : f ⁻¹' I i ∪ f ⁻¹' (⋃ j ∈ {j | j ≠ i}, I j) = f ⁻¹' ⋃ j, I j := by
    ext x
    simp only [mem_union, mem_preimage, mem_iUnion, mem_ofPred_eq, exists_prop]
    constructor
    · rintro (h | ⟨j, -, h⟩)
      · exact ⟨i, h⟩
      · exact ⟨j, h⟩
    · rintro ⟨j, h⟩
      by_cases hj : j = i
      · exact Or.inl (hj ▸ h)
      · exact Or.inr ⟨j, hj, h⟩
  have hB : IsOpen (f ⁻¹' (⋃ j ∈ {j | j ≠ i}, I j)) := by
    rw [preimage_iUnion₂]
    exact isOpen_biUnion fun j _ => isOpen_preimage_of_isCollarInterval hf (hI j)
  have hd : Disjoint (f ⁻¹' I i) (f ⁻¹' (⋃ j ∈ {j | j ≠ i}, I j)) := by
    refine Disjoint.preimage f (disjoint_iUnion₂_right.2 fun j hj => ?_)
    exact hdisj (Ne.symm hj)
  exact IsFinitaryManifold.of_union_left (hAB ▸ hfin)
    (isOpen_preimage_of_isCollarInterval hf (hI i)) hB hd

end IsExcisive

/-- Over a small open interval about a point of `(-1, 1)`, a collar-gluing is the product of
the level set over `0` with the interval; so the preimage of the interval is a finitary
manifold as soon as the product of the level set with the real line is one. -/
theorem IsCollarGluing.exists_Ioo_isFinitaryManifold {M : Type u} [TopologicalSpace M]
    {f : C(M, ℝ)} (hf : IsCollarGluing n f)
    (h₀ : IsFinitaryManifold n ((f ⁻¹' {(0 : ℝ)}) × ℝ)) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    ∃ a b, -1 ≤ a ∧ a < b ∧ b ≤ 1 ∧ t ∈ Ioo a b ∧ IsFinitaryManifold n (f ⁻¹' Ioo a b) := by
  obtain ⟨e, he⟩ := hf.2.2.2 ⟨t, ht⟩
  obtain ⟨V, hV, hVe⟩ := isOpen_induced_iff.1 e.open_baseSet
  have htV : t ∈ V := by
    have : (⟨t, ht⟩ : Ioo (-1 : ℝ) 1) ∈ Subtype.val ⁻¹' V := hVe ▸ he
    exact this
  obtain ⟨l, r, hlr, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hV.mem_nhds htV)
  set a := max l (-1) with ha
  set b := min r 1 with hb
  have hta : t ∈ Ioo a b := ⟨max_lt hlr.1 ht.1, lt_min hlr.2 ht.2⟩
  have hab : a < b := hta.1.trans hta.2
  have hsub₁ : Ioo a b ⊆ Ioo (-1 : ℝ) 1 := fun x hx =>
    ⟨(le_max_right l (-1)).trans_lt hx.1, hx.2.trans_le (min_le_right r 1)⟩
  have hsub₂ : Ioo a b ⊆ V := fun x hx =>
    hsub ⟨(le_max_left l (-1)).trans_lt hx.1, hx.2.trans_le (min_le_left r 1)⟩
  refine ⟨a, b, le_max_right l (-1), hab, min_le_right r 1, hta, ?_⟩
  set s : Set (Ioo (-1 : ℝ) 1) := {x | (x : ℝ) ∈ Ioo a b} with hs
  have hse : s ⊆ e.baseSet := fun x hx => by
    rw [← hVe]
    exact hsub₂ hx
  let h1 : (f ⁻¹' Ioo a b) ≃ₜ ((Ioo (-1 : ℝ) 1).restrictPreimage f ⁻¹' s) :=
    { toFun := fun x => ⟨⟨x.1, hsub₁ x.2⟩, x.2⟩
      invFun := fun y => ⟨y.1.1, y.2⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let h3 : s ≃ₜ Ioo a b :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun y => ⟨⟨y.1, hsub₁ y.2⟩, y.2⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hr : 0 < (b - a) / 2 := by linarith
  have e4 := (OpenPartialHomeomorph.univBall ((a + b) / 2) ((b - a) / 2) :
    OpenPartialHomeomorph ℝ ℝ).toHomeomorphSourceTarget
  have h4 : Ioo a b ≃ₜ ℝ :=
    ((Homeomorph.setCongr (by
      rw [OpenPartialHomeomorph.univBall_target _ hr, Real.Ioo_eq_ball])).trans e4.symm).trans
      ((Homeomorph.setCongr (OpenPartialHomeomorph.univBall_source _ _)).trans
        (Homeomorph.Set.univ ℝ))
  let Φ : (f ⁻¹' Ioo a b) ≃ₜ (f ⁻¹' {(0 : ℝ)}) × ℝ :=
    (h1.trans (e.preimageHomeomorph hse)).trans (((h3.trans h4).prodCongr
      (Homeomorph.refl _)).trans (Homeomorph.prodComm _ _))
  exact h₀.of_isOpenEmbedding Φ.isOpenEmbedding (by rw [Φ.surjective.range_eq]; exact isClosed_univ)

/-- **Connected components of a collar-gluing.**  Let `f` be a collar-gluing of the finitary
manifold `M` whose two pieces and whose collar are finitary.  The sets of connected components
of the preimages `f ⁻¹' U` of the disc-like sets `U` with finitary preimage, with the maps
induced by the inclusions, have the set of connected components of `M` as their colimit: a
component of `M` is a class of components of the two pieces, two of them being identified when
they meet in the collar. -/
theorem nonempty_isColimit_components_preimageCocone {M : Mfld.{u} n} (f : C(M, ℝ))
    (hf : IsCollarGluing n f) (h₁ : IsFinitaryManifold n (f ⁻¹' Ico (-1 : ℝ) 1))
    (h₂ : IsFinitaryManifold n (f ⁻¹' Ioc (-1 : ℝ) 1))
    (h₀ : IsFinitaryManifold n ((f ⁻¹' {(0 : ℝ)}) × ℝ)) :
    Nonempty (Limits.IsColimit
      ((Mfld.components n).mapCocone (IsExcisive.preimageCocone n f))) := by
  rw [Limits.Types.isColimit_iff_coconeTypesIsColimit]
  set F : IsExcisive.DiscLikeIndex n f ⥤ Type u :=
    IsExcisive.preimageFunctor n f ⋙ Mfld.components n with hF
  let pt : ∀ (X : IsExcisive.DiscLikeIndex n f) (z : M), f z ∈ X.down.1 → F.ColimitType :=
    fun X z hz => F.ιColimitType X (ConnectedComponents.mk (⟨z, hz⟩ : f ⁻¹' X.down.1))
  have hmono : ∀ (X Y : IsExcisive.DiscLikeIndex n f) (hXY : X.down.1 ⊆ Y.down.1) (z : M)
      (hz : f z ∈ X.down.1), pt X z hz = pt Y z (hXY hz) := fun X Y hXY z hz =>
    (F.ιColimitType_map (⟨⟨hXY⟩⟩ : X ⟶ Y) _).symm
  have hIco : IsExcisive.IsCollarInterval (Ico (-1 : ℝ) 1) :=
    Or.inl ⟨1, by norm_num, le_rfl, rfl⟩
  have hIoc : IsExcisive.IsCollarInterval (Ioc (-1 : ℝ) 1) :=
    Or.inr (Or.inr ⟨-1, le_rfl, by norm_num, rfl⟩)
  let A : IsExcisive.DiscLikeIndex n f :=
    ⟨⟨Ico (-1 : ℝ) 1, IsExcisive.isDiscLike_of_isCollarInterval hIco, h₁⟩⟩
  let B : IsExcisive.DiscLikeIndex n f :=
    ⟨⟨Ioc (-1 : ℝ) 1, IsExcisive.isDiscLike_of_isCollarInterval hIoc, h₂⟩⟩
  have hB : ∀ z : M, ¬ f z < 1 → f z ∈ Ioc (-1 : ℝ) 1 := fun z hz =>
    ⟨lt_of_lt_of_le (by norm_num) (not_lt.1 hz), (hf.2.1 z).2⟩
  let g : M → F.ColimitType := fun z =>
    if h : f z < 1 then pt A z ⟨(hf.2.1 z).1, h⟩ else pt B z (hB z h)
  have hover : ∀ (z : M) (hzA : f z ∈ Ico (-1 : ℝ) 1) (hzB : f z ∈ Ioc (-1 : ℝ) 1),
      pt A z hzA = pt B z hzB := by
    intro z hzA hzB
    obtain ⟨a, b, ha, hab, hb, hzab, hfin⟩ :=
      hf.exists_Ioo_isFinitaryManifold h₀ (t := f z) ⟨hzB.1, hzA.2⟩
    let XJ : IsExcisive.DiscLikeIndex n f := ⟨⟨Ioo a b,
      IsExcisive.isDiscLike_of_isCollarInterval (Or.inr (Or.inl ⟨a, b, ha, hab, hb, rfl⟩)),
      hfin⟩⟩
    have hJA : Ioo a b ⊆ Ico (-1 : ℝ) 1 := fun x hx => ⟨ha.trans hx.1.le, hx.2.trans_le hb⟩
    have hJB : Ioo a b ⊆ Ioc (-1 : ℝ) 1 := fun x hx => ⟨ha.trans_lt hx.1, hx.2.le.trans hb⟩
    exact (hmono XJ A hJA z hzab).symm.trans (hmono XJ B hJB z hzab)
  have hg : ∀ (X : IsExcisive.DiscLikeIndex n f) (z : M) (hz : f z ∈ X.down.1),
      pt X z hz = g z := by
    intro X z hz
    obtain ⟨I, hI, htI, hIX, hIfin⟩ :=
      IsExcisive.exists_isCollarInterval_of_isDiscLike hf.2.1 X.down.2.1 X.down.2.2 hz
    let XI : IsExcisive.DiscLikeIndex n f :=
      ⟨⟨I, IsExcisive.isDiscLike_of_isCollarInterval hI, hIfin⟩⟩
    rw [← hmono XI X hIX z htI]
    by_cases h1 : f z < 1
    · have hgz : g z = pt A z ⟨(hf.2.1 z).1, h1⟩ := dif_pos h1
      rw [hgz]
      rcases IsExcisive.subset_Ico_or_subset_Ioc_of_isCollarInterval hI with hIA | hIB
      · exact hmono XI A hIA z htI
      · exact (hmono XI B hIB z htI).trans (hover z _ _).symm
    · have hgz : g z = pt B z (hB z h1) := dif_neg h1
      rw [hgz]
      rcases IsExcisive.subset_Ico_or_subset_Ioc_of_isCollarInterval hI with hIA | hIB
      · exact absurd (hIA htI).2 h1
      · exact hmono XI B hIB z htI
  have hloc : IsLocallyConstant g := by
    rw [IsLocallyConstant.iff_exists_open]
    intro z
    have key : ∀ (X : IsExcisive.DiscLikeIndex n f), IsOpen (f ⁻¹' X.down.1) →
        f z ∈ X.down.1 → ∃ U : Set M, IsOpen U ∧ z ∈ U ∧ ∀ z' ∈ U, g z' = g z := by
      intro X hXo hz
      obtain ⟨N, hNo, hzN, hNc⟩ :=
        X.down.2.2.exists_isOpen_isPreconnected (⟨z, hz⟩ : f ⁻¹' X.down.1)
      refine ⟨Subtype.val '' N, hXo.isOpenMap_subtype_val N hNo, ⟨⟨z, hz⟩, hzN, rfl⟩, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      rw [← hg X y.1 y.2, ← hg X z hz]
      have hyz : (ConnectedComponents.mk y : ConnectedComponents (f ⁻¹' X.down.1)) =
          ConnectedComponents.mk ⟨z, hz⟩ :=
        ConnectedComponents.coe_eq_coe'.2 (hNc.subset_connectedComponent hzN hy)
      exact congrArg (F.ιColimitType X) hyz
    by_cases h1 : f z < 1
    · exact key A (IsExcisive.isOpen_preimage_of_isCollarInterval hf.2.1 hIco) ⟨(hf.2.1 z).1, h1⟩
    · exact key B (IsExcisive.isOpen_preimage_of_isCollarInterval hf.2.1 hIoc) (hB z h1)
  refine ⟨⟨?_, ?_⟩⟩
  · intro p q hpq
    obtain ⟨X, x, rfl⟩ := F.ιColimitType_jointly_surjective p
    obtain ⟨Y, y, rfl⟩ := F.ιColimitType_jointly_surjective q
    obtain ⟨⟨z, hz⟩, rfl⟩ := ConnectedComponents.surjective_coe x
    obtain ⟨⟨z', hz'⟩, rfl⟩ := ConnectedComponents.surjective_coe y
    have hzz' : (ConnectedComponents.mk z : ConnectedComponents M) = ConnectedComponents.mk z' :=
      hpq
    have hgg : g z = g z' :=
      hloc.apply_eq_of_isPreconnected isPreconnected_connectedComponent
        (ConnectedComponents.coe_eq_coe'.1 hzz') mem_connectedComponent
    exact (hg X z hz).trans (hgg.trans (hg Y z' hz').symm)
  · rw [Functor.CoconeTypes.descColimitType_surjective_iff]
    intro m
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe m
    by_cases h1 : f z < 1
    · exact ⟨A, ConnectedComponents.mk ⟨z, (hf.2.1 z).1, h1⟩, rfl⟩
    · exact ⟨B, ConnectedComponents.mk ⟨z, hB z h1⟩, rfl⟩

end FactorizationHomology
