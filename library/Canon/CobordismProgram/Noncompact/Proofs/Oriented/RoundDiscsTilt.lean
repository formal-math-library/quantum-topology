import Canon.CobordismProgram.Noncompact.Proofs.Oriented.RoundDiscsSmooth
import Canon.Lemmas.CobordismLow.Equivariant.SingularOrbits
import Canon.Lemmas.CobordismProgram.CalabiYau.DiscModel
import Canon.Lemmas.CobordismProgram.CalabiYau.RoundDiscReaches

/-!
# Scaling the tilts of round discs

A family of round discs has a continuous family of base points, along which orthonormal frames
exist, and with them smooth planes and tilts.  So the tilts may be scaled by a smooth function
with values between zero and one.  Scaling them down to zero along the interval deforms the space
of round discs onto the discs without tilt, which stay fixed.

## Main definitions

* `CobordismProgram.Oriented.discBasePoints`: the base points of a simplex of round discs.
* `CobordismProgram.Oriented.untiltedDiscs`: the round discs without tilt.
* `CobordismProgram.Oriented.tiltHomotopy`, `untilt`: the deformation and its end.

## Main results

* `CobordismProgram.Oriented.exists_smooth_discData`: smooth data along given frames.
* `CobordismProgram.Oriented.homOfLE_untilt`: the untilted discs stay fixed.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Set Bundle
open Canon Canon.Bordism HigherCat HigherBord CobordismLow
open scoped ContDiff

noncomputable section

namespace CobordismProgram.Oriented

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]

section Families

variable {l l' : ℕ} {k : Fin 2 → ℕ}
  {p q : StableStrTuple (EuclideanSpace ℝ (Fin 2)) E 2 2 1 k l}

/-- The data of a disc are those of its restrictions. -/
theorem IsDiscData.spatial {f : Fin (l' + 1) → Fin (l + 1)} {s : ExtSimplex l'}
    {β : OrthonormalFrameB 2 E} {v : StableTuple 2} {c : Fin 2 → ℝ}
    (h : IsDiscData p (ExtSimplex.map f s) β v c) : IsDiscData (p.spatial f) s β v c := by
  refine ⟨h.1, h.2.1, fun z hz ↦ ?_⟩
  subst hz
  refine (h.2.2 (GraphInf.map f z) rfl).trans
    (exists₂_congr fun w a ↦ and_congr_right fun _ ↦ ⟨fun e ↦ ?_, fun e ↦ ?_⟩)
  · obtain ⟨⟨⟨y, t, s⟩, u⟩, e'⟩ := z
    exact Prod.ext (Prod.ext (Prod.ext (congrArg (·.1.1.1) e)
      (Prod.ext (congrArg (·.1.1.2.1) e) rfl)) (congrArg (·.1.2) e)) (congrArg (·.2) e)
  · exact congrArg (GraphInf.map f) e

/-- Families of round discs with common data are equal. -/
theorem eq_of_forall_isDiscData (hp : IsRoundDiscFamily E p.1.1 (p.1.2 0))
    (hq : IsRoundDiscFamily E q.1.1 (q.1.2 0))
    (h : ∀ s, ∃ β v c, IsDiscData p s β v c ∧ IsDiscData q s β v c) : p = q := by
  refine Subtype.ext (Prod.ext (funext fun i ↦ IntSimplex.ext (funext fun j ↦ ?_)
    (funext fun j ↦ ?_)) (funext fun β ↦ Set.ext fun z ↦ ?_))
  · exact funext fun s ↦ (hp.1 i j s).1.trans (hq.1 i j s).1.symm
  · exact funext fun s ↦ (hp.1 i j s).2.trans (hq.1 i j s).2.symm
  · obtain rfl : β = 0 := Subsingleton.elim _ _
    obtain ⟨β, v, c, h₁, h₂⟩ := h z.1.1.2.2
    exact (h₁.2.2 z rfl).trans (h₂.2.2 z rfl).symm

variable [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]

/-- The point under a class. -/
def classBase : FrameClass 2 E → X :=
  Quotient.lift (fun z ↦ z.1.proj) fun z z' ⟨g, hg, _⟩ ↦ by
    show z.1.proj = z'.1.proj
    rw [← hg]
    rfl

/-- The centres of the discs of a family lie on it. -/
theorem zero_mem_total (h : IsRoundDiscFamily E p.1.1 (p.1.2 0)) (s : ExtSimplex l) :
    ((0 : Bordism.Ambient 2), s) ∈ p.forget.toFamily.total := by
  obtain ⟨β, v, c, hd⟩ := exists_isDiscData h s
  exact discPoint_zero v c ▸ hd.mem_total (w := 0) (by norm_num)

/-- The base points of a family of round discs, read off the classes at the centres. -/
def discBasePoints (h : IsRoundDiscFamily E p.1.1 (p.1.2 0)) : C(ExtSimplex l, X) :=
  ⟨fun s ↦ classBase (classAt p ⟨(0, s), zero_mem_total h s⟩),
    (Continuous.quotient_lift (OrthonormalFrameB.continuous_proj.comp continuous_fst) _).comp
      ((continuous_classAt p).comp ((continuous_const.prodMk continuous_id).subtype_mk _))⟩

/-- All data of a disc lie over its base point. -/
theorem IsDiscData.discBasePoints_eq (h : IsRoundDiscFamily E p.1.1 (p.1.2 0)) {s : ExtSimplex l}
    {β : OrthonormalFrameB 2 E} {v : StableTuple 2} {c : Fin 2 → ℝ} (hd : IsDiscData p s β v c) :
    discBasePoints h s = β.proj := by
  refine congrArg classBase (classAt_disc hd (w := 0) (by norm_num) ?_)
  exact Prod.ext (discPoint_zero v c) rfl

/-- Orthonormal frames exist along a family of points over an extended simplex. -/
theorem exists_frames_lift (x : C(ExtSimplex l, X)) :
    ∃ β : C(ExtSimplex l, OrthonormalFrameB 2 E), ∀ s, (β s).proj = x s :=
  exists_extSimplex_lift (fun b ↦
    let ⟨e, he, _⟩ := OrthonormalFrameB.isPrincipalBundle_proj (n := 2) (E := E) b
    ⟨e, he⟩) x

/-- **Smooth data along frames**: in any large number of coordinates a family of round discs has,
along given frames over its base points, continuous vectors and tilts with smooth projections and
tilt vectors. -/
theorem exists_smooth_discData (h : IsRoundDiscFamily E p.1.1 (p.1.2 0))
    (β : C(ExtSimplex l, OrthonormalFrameB 2 E)) (hβ : ∀ s, (β s).proj = discBasePoints h s)
    (M : ℕ) :
    ∃ (N : ℕ) (V : C(ExtSimplex l, Fin 2 → Fin N → ℝ)) (C : C(ExtSimplex l, Fin 2 → ℝ)), M ≤ N ∧
      (∀ s, IsPair (V s)) ∧ (∀ s, IsDiscData p s (β s) (extendPair (V s)) (C s)) ∧
      ExtSimplex.IsSmooth (fun s ↦ fun r r' : Fin N ↦ ∑ j, V s j r * V s j r') ∧
      ExtSimplex.IsSmooth (fun s ↦ fun r : Fin N ↦ ∑ j, C s j * V s j r) := by
  have hdata : ∀ s, ∃ v c, IsDiscData p s (β s) v c := fun s ↦ by
    obtain ⟨β', v, c, hd⟩ := exists_isDiscData h s
    exact hd.exists_data ((hβ s).trans (hd.discBasePoints_eq h))
  choose v c hd using hdata
  obtain ⟨hvc, hcc⟩ := continuous_discData β.continuous hd
  obtain ⟨N₀, hN₀⟩ := exists_forall_discData_eq_zero hd
  obtain ⟨r, hr⟩ := exists_isSmooth_discData p
  let N := max M (max N₀ r)
  obtain ⟨V, hext⟩ := exists_truncation (N := N) ⟨v, hvc⟩ fun s j i hi ↦
    hN₀ s j i (le_trans ((le_max_left N₀ r).trans (le_max_right M _)) hi)
  replace hext : ∀ s, extendPair (V s) = v s := hext
  have hpair : ∀ s, IsPair (V s) := fun s ↦ ((hext s).symm ▸ (hd s).1).isPair
  have hdV : ∀ s, IsDiscData p s (β s) (extendPair (V s)) (c s) := fun s ↦ (hext s).symm ▸ hd s
  exact ⟨N, V, ⟨c, hcc⟩, le_max_left _ _, hpair, hdV,
    hr N ((le_max_right _ _).trans (le_max_right _ _)) β V c hpair hdV⟩

/-- **Tilts scale**: there is a family with the same planes and the tilts multiplied by a smooth
function with values in the unit interval. -/
theorem exists_scaled (h : IsRoundDiscFamily E p.1.1 (p.1.2 0)) (hk : ∀ i, 1 ≤ k i)
    {ψ : ExtSimplex l → ℝ} (hψ : ExtSimplex.IsSmooth ψ) (h01 : ∀ s, ψ s ∈ Icc (0 : ℝ) 1) :
    ∃ q : StableStrTuple (EuclideanSpace ℝ (Fin 2)) E 2 2 1 k l,
      IsRoundDiscFamily E q.1.1 (q.1.2 0) ∧
        ∀ s β v c, IsDiscData p s β v c → IsDiscData q s β v (ψ s • c) := by
  obtain ⟨β, hβ⟩ := exists_frames_lift (E := E) (discBasePoints h)
  obtain ⟨N, V, C, -, hV, hd, hP, hu⟩ := exists_smooth_discData h β hβ 0
  obtain ⟨g, hg, hgψ⟩ := hψ
  obtain ⟨G, hG, hGu⟩ := hu
  let C' : C(ExtSimplex l, Fin 2 → ℝ) := ⟨fun s ↦ ψ s • C s,
    ((hg.continuous.comp continuous_subtype_val).congr hgψ).smul C.continuous⟩
  have hC' : ∀ s, C' s 0 ^ 2 + C' s 1 ^ 2 ≤ 1 := fun s ↦ by
    refine le_trans (le_of_eq (?_ : _ = ψ s ^ 2 * (C s 0 ^ 2 + C s 1 ^ 2))) ?_
    · simp [C']
      ring
    · exact mul_le_one₀ (pow_le_one₀ (h01 s).1 (h01 s).2) (by positivity) (hd s).2.1
  have hu' : ExtSimplex.IsSmooth fun s ↦ fun r : Fin N ↦ ∑ j, C' s j * V s j r :=
    ⟨fun x ↦ g x • G x, hg.smul hG, fun s ↦ funext fun r ↦ by
      simp only [C', ContinuousMap.coe_mk, Pi.smul_apply, smul_eq_mul, hgψ, hGu, mul_assoc,
        Finset.mul_sum]⟩
  obtain ⟨q, hq, hqd⟩ := exists_disc hV hC' hP hu' hk β
  refine ⟨q, hq, fun s β' v c hd' ↦ ?_⟩
  obtain ⟨g', hg'⟩ : ∃ g' : Matrix.orthogonalGroup (Fin 2) ℝ, g' • β s = β' := by
    obtain ⟨x, b⟩ := β'
    have hx : x = (β s).proj := ((hβ s).trans (hd'.discBasePoints_eq h)).symm
    subst hx
    exact ⟨frameMatrix (β s).basis b,
      congrArg (OrthonormalFrameB.mk _) (rotateBasis_frameMatrix _ _)⟩
  obtain ⟨rfl, rfl⟩ := ((hg' ▸ (hd s).turn g') : IsDiscData p s β' _ _).unique hd'
  have := hg' ▸ (hqd s).turn g'
  refine Eq.mp (congrArg (IsDiscData q s β' _) ?_) this
  funext j
  simp [C', Canon.frameSMul, Fin.sum_univ_two]
  ring

end Families

variable (E)

/-- The round discs without tilt. -/
def untiltedDiscs :
    ((Functor.uncurry.obj (ncPart E)).obj cellTop).Subcomplex where
  obj L := {p | p ∈ (roundDiscs E).obj L ∧
    ∀ s, ∃ β v, IsDiscData p.1 s β v 0}
  map f _ hp := ⟨(roundDiscs E).map f hp.1, fun _ ↦
    let ⟨β, v, hd⟩ := hp.2 _
    ⟨β, v, hd.spatial⟩⟩

/-- The discs without tilt are round discs. -/
theorem untiltedDiscs_le : untiltedDiscs E ≤ roundDiscs E := fun _ _ hp ↦ hp.1

variable {E} [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]

/-- Both intervals of a round disc are two. -/
theorem one_le_cellTop_len (i : Fin 2) : 1 ≤ (cellTop.2.unop i).len := by
  revert i
  exact Fin.forall_fin_two.2 ⟨le_rfl, le_rfl⟩

variable {L : SimplexCategoryᵒᵖ}

/-- A coordinate of an image is zero where no vertex goes. -/
theorem map_apply_eq_zero {m l : ℕ} (f : Fin (m + 1) → Fin (l + 1)) (s : ExtSimplex m)
    {j : Fin (l + 1)} (h : ∀ i, f i ≠ j) : (ExtSimplex.map f s).1 j = 0 := by
  simp [ExtSimplex.map, ExtSimplex.pushforward, Finset.filter_false_of_mem fun i _ ↦ h i]

/-- A coordinate of an image is one where all vertices go. -/
theorem map_apply_eq_one {m l : ℕ} (f : Fin (m + 1) → Fin (l + 1)) (s : ExtSimplex m)
    {j : Fin (l + 1)} (h : ∀ i, f i = j) : (ExtSimplex.map f s).1 j = 1 := by
  simp [ExtSimplex.map, ExtSimplex.pushforward, Finset.filter_true_of_mem fun i _ ↦ h i, s.2]

/-- The factor of the tilts along a simplex of the interval. -/
def tiltFactor (τ : (Δ[1] : SSet.{0}).obj L) (s : ExtSimplex L.unop.len) : ℝ :=
  1 - Real.smoothTransition ((ExtSimplex.map (SSet.stdSimplex.objEquiv τ).toOrderHom s).1 1)

/-- The factor is smooth. -/
theorem isSmooth_tiltFactor (τ : (Δ[1] : SSet.{0}).obj L) :
    ExtSimplex.IsSmooth (tiltFactor τ) := by
  exact ⟨fun x ↦ 1 - Real.smoothTransition
      (ExtSimplex.pushforward (SSet.stdSimplex.objEquiv τ).toOrderHom x 1),
    contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_apply ℝ ℝ (1 : Fin 2)).comp
      (ExtSimplex.pushforward _).contDiff)), fun s ↦ rfl⟩

/-- The factor lies in the unit interval. -/
theorem tiltFactor_mem (τ : (Δ[1] : SSet.{0}).obj L) (s : ExtSimplex L.unop.len) :
    tiltFactor τ s ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 (Real.smoothTransition.le_one _),
    sub_le_self _ (Real.smoothTransition.nonneg _)⟩

/-- A simplex with scaled tilts. -/
theorem exists_tilted (p : (roundDiscs E : SSet.{0}).obj L) (τ : (Δ[1] : SSet.{0}).obj L) :
    ∃ q : (roundDiscs E : SSet.{0}).obj L, ∀ s β v c,
      IsDiscData p.1.1 s β v c → IsDiscData q.1.1 s β v (tiltFactor τ s • c) := by
  obtain ⟨q, hq, hd⟩ := exists_scaled (p := p.1.1) p.2 one_le_cellTop_len
    (isSmooth_tiltFactor τ) (tiltFactor_mem τ)
  exact ⟨⟨⟨q, isNoncompactTuple_of_isRoundDiscFamily hq⟩, hq⟩, hd⟩

/-- The simplex with scaled tilts is determined by the data. -/
theorem tilted_unique {p : (roundDiscs E : SSet.{0}).obj L} {τ : (Δ[1] : SSet.{0}).obj L}
    {q q' : (roundDiscs E : SSet.{0}).obj L}
    (h : ∀ s β v c, IsDiscData p.1.1 s β v c → IsDiscData q.1.1 s β v (tiltFactor τ s • c))
    (h' : ∀ s β v c, IsDiscData p.1.1 s β v c → IsDiscData q'.1.1 s β v (tiltFactor τ s • c)) :
    q = q' :=
  Subtype.ext (Subtype.ext (eq_of_forall_isDiscData q.2 q'.2 fun s ↦
    let ⟨β, v, c, hd⟩ := exists_isDiscData (p := p.1.1) p.2 s
    ⟨β, v, _, h s β v c hd, h' s β v c hd⟩))

variable (E) in
/-- **The tilts shrink along the interval.** -/
def tiltHomotopy : (roundDiscs E : SSet.{0}) ⊗ Δ[1] ⟶ (roundDiscs E : SSet.{0}) where
  app _ := ↾fun z ↦ (exists_tilted z.1 z.2).choose
  naturality L L' f := by
    ext z
    refine tilted_unique (exists_tilted _ _).choose_spec fun s β v c hd ↦ ?_
    obtain ⟨β', v', c', hd'⟩ := exists_isDiscData (p := z.1.1.1) z.1.2
      (ExtSimplex.map f.unop.toOrderHom s)
    obtain ⟨v'', c'', hd''⟩ := hd'.exists_data (hd.proj_eq hd'.spatial)
    obtain ⟨rfl, rfl⟩ := hd.unique hd''.spatial
    refine Eq.mp (congrArg (fun t ↦ IsDiscData _ s β v (t • c)) ?_)
      ((exists_tilted z.1 z.2).choose_spec _ β v c hd'').spatial
    show 1 - Real.smoothTransition _ = 1 - Real.smoothTransition _
    rw [← ExtSimplex.map_comp]
    rfl

/-- The end of the deformation keeps the tilts. -/
theorem tiltHomotopy_zero :
    lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ tiltHomotopy E = 𝟙 _ := by
  ext L p
  refine tilted_unique (exists_tilted _ _).choose_spec fun s β v c hd ↦ ?_
  suffices tiltFactor _ s = 1 by rw [this, one_smul]; exact hd
  rw [tiltFactor, map_apply_eq_zero _ s fun i ↦ ?_, Real.smoothTransition.zero, sub_zero]
  exact zero_ne_one

/-- The other end has no tilt. -/
theorem tiltHomotopy_one_mem (p : (roundDiscs E : SSet.{0}).obj L) :
    ((lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ tiltHomotopy E).app L p).1 ∈
      (untiltedDiscs E).obj L := by
  set τ := (SSet.const (X := (roundDiscs E : SSet.{0})) (SSet.stdSimplex.obj₀Equiv.symm 1 :
    (Δ[1] : SSet.{0}) _⦋0⦌)).app L p
  refine ⟨(exists_tilted p τ).choose.2, fun s ↦ ?_⟩
  obtain ⟨β, v, c, hd⟩ := exists_isDiscData (p := p.1.1) p.2 s
  refine ⟨β, v, ?_⟩
  suffices h : tiltFactor τ s = 0 by
    have := (exists_tilted p τ).choose_spec s β v c hd
    rwa [h, zero_smul] at this
  rw [tiltFactor, map_apply_eq_one _ s fun i ↦ ?_, Real.smoothTransition.one, sub_self]
  rfl

variable (E) in
/-- **The round discs retract to those without tilt.** -/
def untilt : (roundDiscs E : SSet.{0}) ⟶ (untiltedDiscs E : SSet.{0}) :=
  SSet.Subcomplex.lift (lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫
    tiltHomotopy E ≫ (roundDiscs E).ι) (by
      rintro L _ ⟨p, rfl⟩
      exact tiltHomotopy_one_mem p)

/-- Untilting is the end of the deformation. -/
theorem untilt_homOfLE : untilt E ≫ SSet.Subcomplex.homOfLE (untiltedDiscs_le E) =
    lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ tiltHomotopy E :=
  rfl

/-- **The discs without tilt stay fixed.** -/
theorem homOfLE_untilt : SSet.Subcomplex.homOfLE (untiltedDiscs_le E) ≫ untilt E = 𝟙 _ := by
  ext L p
  refine Subtype.ext (congrArg Subtype.val (tilted_unique (p := ⟨p.1, p.2.1⟩)
    (q' := (⟨p.1, p.2.1⟩ : (roundDiscs E : SSet.{0}).obj L))
    (exists_tilted _ _).choose_spec fun s β v c hd ↦ ?_) :)
  obtain ⟨β', v', hd'⟩ := p.2.2 s
  obtain ⟨g, hg⟩ : ∃ g : Matrix.orthogonalGroup (Fin 2) ℝ, g • β' = β := by
    obtain ⟨x, b⟩ := β
    obtain rfl : x = β'.proj := hd.proj_eq hd'
    exact ⟨frameMatrix β'.basis b, congrArg (OrthonormalFrameB.mk _) (rotateBasis_frameMatrix _ _)⟩
  obtain ⟨-, hc⟩ := hd.unique (hg ▸ hd'.turn g : IsDiscData p.1.1 s β _ _)
  rw [show c = 0 by rw [hc]; funext j; simp [Canon.frameSMul]] at hd ⊢
  simpa using hd

end CobordismProgram.Oriented

end
