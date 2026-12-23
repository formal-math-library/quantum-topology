/-
Changes of the heights of families of bordisms over one box.
-/
import Canon.Lemmas.Bordism.Higher.ClassifyingSpace.OrientedKind
import Canon.Lemmas.Bordism.Higher.ClassifyingSpace.Groupoid
import Canon.TangleGeneral.Generation.Proofs.Classes.Moved

/-!
# Moving families of bordisms and their isomorphisms along the heights

The isomorphisms of bordisms over a single box keep all heights.  So an increasing diffeomorphism of
the heights moves the chains of isomorphisms of such bordisms.

## Main definitions

* `HigherBord.FamilyKind.Chain.move m`: the chain of isomorphisms of oriented bordisms moved along
  `m`.
-/

open Filter Topology Set
open scoped ContDiff
open TangleGeneral.Generation (BoxMove)

noncomputable section

namespace HigherBord

variable {r n d l N N' : ℕ} {k : Fin d → ℕ}

/-- Smooth functions move with the family. -/
theorem IsSmoothAlong.move {σ : PBordSimplex r n d k l} {g : Total r d l → ℝ}
    {g' : Total r d l → (Fin r → ℝ) × (Fin d → ℝ) → ℝ} (hg : IsSmoothAlong σ.M g g')
    (m : BoxMove d l) : IsSmoothAlong (m.moveFamily σ).M (fun x => g (m.pullback x))
      fun x v => g' (m.pullback x) (v.1, m.factor x * v.2) := by
  intro x hx
  obtain ⟨Ψ, hΨ, hΨm, -, hD⟩ := m.exists_ambient r
  obtain ⟨G, hG, hGg⟩ := hg _ hx
  refine ⟨G ∘ Ψ, hG.comp hΨ, ?_⟩
  rw [← hΨm] at hGg
  filter_upwards [hΨ.continuous.continuousAt.eventually hGg] with e he y hy hye
  subst hye
  obtain ⟨h₁, h₂⟩ := he _ hy (hΨm y).symm
  refine ⟨h₁, fun v hv => (h₂ _ ((m.mem_verticalSpace_pullback_iff σ hy v).1 hv)).trans ?_⟩
  obtain ⟨D, hD⟩ := hD y
  rw [fderiv_comp _ (hG.differentiable (by simp) _) (hΨ.differentiable (by simp) _),
    ContinuousLinearMap.comp_apply, hD]
  congr 1
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
  simp [BoxMove.factor]

section Box

variable {σ : PBordSimplex r n d (fun _ => 0) l} {φ : Total r d l → PointInf d}
  {φ' : Total r d l → (Fin r → ℝ) × (Fin d → ℝ) → PointInf d}

/-- An isomorphism of bordisms over a single box keeps all heights. -/
theorem IsReembedding.snd_eq (h : IsReembedding σ φ φ') {x : Total r d l} (hx : x ∈ σ.M) :
    (φ x).2 = x.2.1 ∧ ∀ v ∈ verticalSpace σ.M x, (φ' x v).2 = v.2 := by
  have key := fun b => h.cut b 0 x hx (σ.subset_box x hx b).1.le (σ.subset_box x hx b).2.le b le_rfl
  exact ⟨funext fun b => (key b).1, fun v hv => funext fun b => (key b).2 v hv⟩

/-- The reembedding of a moved family. -/
theorem IsReembedding.stretch (h : IsReembedding σ φ φ') (m : BoxMove d l) :
    IsReembedding (m.moveFamily σ) (fun x => ((φ (m.pullback x)).1, x.2.1))
      fun x v => ((φ' (m.pullback x) (v.1, m.factor x * v.2)).1, v.2) where
  smooth_fst i := (h.smooth_fst i).move m
  smooth_snd a := IsSmoothAlong.coord_snd _ a
  finite := by
    obtain ⟨N, hN⟩ := h.finite
    exact ⟨N, fun i hi x hx => ⟨(hN i hi _ hx).1, fun v hv =>
      (hN i hi _ hx).2 _ ((m.mem_verticalSpace_pullback_iff σ hx v).1 hv)⟩⟩
  bounded := by
    obtain ⟨C, hC⟩ := h.bounded
    exact ⟨C, fun x hx => hC _ hx⟩
  injective x hx y hy hs hxy := by
    have h₁ : x.2.1 = y.2.1 := (congrArg Prod.snd hxy :)
    have h₂ : (m.pullback x).2 = (m.pullback y).2 :=
      congrArg (fun q : (Fin d → ℝ) × ExtSimplex l => (fun i => m.toFun i q.2 (q.1 i), q.2))
        (Prod.ext h₁ hs : x.2 = y.2)
    have h₃ := h.injective _ hx _ hy hs (Prod.ext (congrArg Prod.fst hxy :)
      ((h.snd_eq hx).1.trans ((congrArg Prod.fst h₂).trans (h.snd_eq hy).1.symm)))
    exact Prod.ext (congrArg Prod.fst h₃ :) (Prod.ext h₁ hs)
  immersive x hx v hv h0 := by
    have hv' := (m.mem_verticalSpace_pullback_iff σ hx v).1 hv
    have h₂ : v.2 = 0 := congrArg Prod.snd h0
    have h₃ := h.immersive _ hx _ hv' (Prod.ext (congrArg Prod.fst h0 :)
      (((h.snd_eq hx).2 _ hv').trans (by rw [h₂, mul_zero]; rfl)))
    exact Prod.ext (congrArg Prod.fst h₃ :) h₂
  cut a j x hx _ _ b _ := ⟨rfl, fun v _ => rfl⟩
  below a j x _ hx := hx
  above a j x _ hx := hx

end Box

section Tuple

variable {ν Y : Type} (m : BoxMove d l)

/-- The vectors at a point are multiplied by the derivative of the move. -/
def stretch (x : Total r d l) :
    ((Fin r → ℝ) × (Fin d → ℝ)) ≃ₗ[ℝ] ((Fin r → ℝ) × (Fin d → ℝ)) where
  toFun v := (v.1, m.factor x * v.2)
  invFun v := (v.1, v.2 / m.factor x)
  map_add' _ _ := Prod.ext rfl (mul_add _ _ _)
  map_smul' _ _ := Prod.ext rfl (mul_smul_comm _ _ _)
  left_inv _ := Prod.ext rfl (funext fun i => mul_div_cancel_left₀ _ (m.deriv_pos i _ _).ne')
  right_inv _ := Prod.ext rfl (funext fun i => mul_div_cancel₀ _ (m.deriv_pos i _ _).ne')

/-- The tuples of vertical vectors of a moved family as tuples of the family. -/
def moveTuple (σ : PBordSimplex r n d k l) (q : verticalTuples ν (m.moveFamily σ).M) :
    verticalTuples ν σ.M :=
  ⟨(m.pullback q.1.1, fun a => stretch m q.1.1 (q.1.2 a)), q.2.1, fun a =>
    (m.mem_verticalSpace_pullback_iff σ q.2.1 _).1 (q.2.2 a)⟩

theorem continuous_moveTuple (σ : PBordSimplex r n d k l) :
    Continuous (moveTuple m σ : verticalTuples ν _ → _) := by
  have h₀ : Continuous fun q : verticalTuples ν (m.moveFamily σ).M => q.1.1 :=
    continuous_fst.comp continuous_subtype_val
  refine Continuous.subtype_mk ((m.continuous_pullback.comp h₀).prodMk
    (continuous_pi fun a => ?_)) _
  have h₁ : Continuous fun q : verticalTuples ν (m.moveFamily σ).M => q.1.2 a :=
    (continuous_apply a).comp (continuous_snd.comp continuous_subtype_val)
  refine (continuous_fst.comp h₁).prodMk (continuous_pi fun i => Continuous.mul ?_
    ((continuous_apply i).comp (continuous_snd.comp h₁)))
  exact (m.continuous_deriv i).comp ((continuous_snd.comp (continuous_snd.comp h₀)).prodMk
    ((continuous_apply i).comp (continuous_fst.comp (continuous_snd.comp h₀))))

theorem moveTuple_surjective (σ : PBordSimplex r n d k l) :
    Function.Surjective (moveTuple m σ : verticalTuples ν _ → _) := fun q => by
  let x : Total r d l := (q.1.1.1, fun j => m.inv j q.1.1.2.2 (q.1.1.2.1 j), q.1.1.2.2)
  have hx : m.pullback x = q.1.1 :=
    Prod.ext rfl (Prod.ext (funext fun j => m.toFun_inv j _ _) rfl)
  have hxM : m.pullback x ∈ σ.M := hx ▸ q.2.1
  have hv : ∀ a, stretch m x ((stretch m x).symm (q.1.2 a)) = q.1.2 a := fun a =>
    (stretch m x).apply_symm_apply _
  have hvM : ∀ a, stretch m x ((stretch m x).symm (q.1.2 a)) ∈ verticalSpace σ.M (m.pullback x) :=
    fun a => by
      rw [hv, hx]
      exact q.2.2 a
  exact ⟨⟨(x, fun a => (stretch m x).symm (q.1.2 a)), hxM, fun a =>
    (m.mem_verticalSpace_pullback_iff σ hxM _).2 (hvM a)⟩, Subtype.ext (Prod.ext hx (funext hv))⟩

/-- Orientations move with the family. -/
theorem mem_move {σ : PBordSimplex r n d k l} {f : verticalTuples (Fin n) σ.M → SignType}
    (hf : (orientedKind n k).Mem σ f) :
    (orientedKind n k).Mem (m.moveFamily σ) fun q => f (moveTuple m σ q) := by
  refine ⟨fun x => ?_, fun s hs => (hf.2 s hs).preimage (continuous_moveTuple m σ)⟩
  have h : verticalSpace (m.moveFamily σ).M x =
      (verticalSpace σ.M (m.pullback x)).comap (stretch m x.1).toLinearMap :=
    Submodule.ext fun v => m.mem_verticalSpace_pullback_iff σ x.2 v
  exact (hf.1 ⟨m.pullback x, x.2⟩).comp ((LinearEquiv.ofEq _ _ h).trans
    ((stretch m x.1).ofSubmodule' _))

/-- A point of `ℝ^∞ × ℝ^d` with a tuple of vectors, moved. -/
def movePair (s : ExtSimplex l) :
    PointInf d × (ν → PointInf d) ≃ PointInf d × (ν → PointInf d) where
  toFun p := ((p.1.1, fun j => m.toFun j s (p.1.2 j)),
    fun a => ((p.2 a).1, fun j => deriv (m.toFun j s) (p.1.2 j) * (p.2 a).2 j))
  invFun p := ((p.1.1, fun j => m.inv j s (p.1.2 j)),
    fun a => ((p.2 a).1, fun j => (p.2 a).2 j / deriv (m.toFun j s) (m.inv j s (p.1.2 j))))
  left_inv p := by
    have h : ∀ j, m.inv j s (m.toFun j s (p.1.2 j)) = p.1.2 j := fun j =>
      (m.strictMono j s).injective (m.toFun_inv j s _)
    simp only [h]
    exact Prod.ext rfl (funext fun a => Prod.ext rfl (funext fun j =>
      mul_div_cancel_left₀ _ (m.deriv_pos j _ _).ne'))
  right_inv p := Prod.ext (Prod.ext rfl (funext fun j => m.toFun_inv j s _))
    (funext fun a => Prod.ext rfl (funext fun j => mul_div_cancel₀ _ (m.deriv_pos j _ _).ne'))

/-- A point of the space containing the graphs of chains of isomorphisms, moved. -/
def moveChainPoint (z : ChainPoint ν Y d N l) : ChainPoint ν Y d N l :=
  ((fun i => movePair m z.1.2 (z.1.1 i), z.1.2), z.2)

variable {m}

theorem moveChainPoint_injective :
    Function.Injective (moveChainPoint m : ChainPoint ν Y d N l → ChainPoint ν Y d N l) :=
  fun z w h => by
    have hs : z.1.2 = w.1.2 := congrArg (fun z => z.1.2) h
    refine Prod.ext (Prod.ext (funext fun i => (movePair m z.1.2).injective ?_) hs)
      (congrArg Prod.snd h :)
    rw [show movePair m z.1.2 (z.1.1 i) = _ from congrFun (congrArg (fun z => z.1.1) h) i]
    exact congrArg (fun s => movePair m s (w.1.1 i)) hs.symm

theorem moveChainPoint_surjective :
    Function.Surjective (moveChainPoint m : ChainPoint ν Y d N l → ChainPoint ν Y d N l) :=
  fun z => ⟨((fun i => (movePair m z.1.2).symm (z.1.1 i), z.1.2), z.2),
    Prod.ext (Prod.ext (funext fun _ => Equiv.apply_symm_apply _ _) rfl) rfl⟩

end Tuple

/-- The graph of the chain of isomorphisms of moved families. -/
theorem preimage_chainGraph {ν Y : Type} {σ : PBordSimplex r n d (fun _ => 0) l} (m : BoxMove d l)
    {f : verticalTuples ν σ.M → Y} {φ : Fin (N + 1) → Total r d l → PointInf d}
    {φ' : Fin (N + 1) → Total r d l → (Fin r → ℝ) × (Fin d → ℝ) → PointInf d}
    (hφ : ∀ i, IsReembedding σ (φ i) (φ' i)) :
    chainGraph (M := (m.moveFamily σ).M) (fun i x => ((φ i (m.pullback x)).1, x.2.1))
      (fun i x v => ((φ' i (m.pullback x) (v.1, m.factor x * v.2)).1, v.2))
      (fun q => f (moveTuple m σ q)) = moveChainPoint m ⁻¹' chainGraph φ φ' f := by
  have key : ∀ q : verticalTuples ν (m.moveFamily σ).M, moveChainPoint m
      ((fun i => (((φ i (m.pullback q.1.1)).1, q.1.1.2.1), fun a =>
        ((φ' i (m.pullback q.1.1) ((q.1.2 a).1, m.factor q.1.1 * (q.1.2 a).2)).1, (q.1.2 a).2)),
        q.1.1.2.2), f (moveTuple m σ q)) =
      ((fun i => (φ i (moveTuple m σ q).1.1, fun a => φ' i (moveTuple m σ q).1.1
        ((moveTuple m σ q).1.2 a)), (moveTuple m σ q).1.1.2.2), f (moveTuple m σ q)) := fun q => by
    refine Prod.ext (Prod.ext (funext fun i => ?_) rfl) rfl
    obtain ⟨h₁, h₂⟩ := (hφ i).snd_eq (moveTuple m σ q).2.1
    exact Prod.ext (Prod.ext rfl h₁.symm)
      (funext fun a => Prod.ext rfl (h₂ _ ((moveTuple m σ q).2.2 a)).symm)
  refine Subset.antisymm ?_ fun z hz => ?_
  · rintro _ ⟨q, rfl⟩
    exact ⟨moveTuple m σ q, (key q).symm⟩
  · obtain ⟨q, hq⟩ := hz
    obtain ⟨q, rfl⟩ := moveTuple_surjective m σ q
    exact ⟨q, moveChainPoint_injective ((key q).trans hq)⟩

namespace FamilyKind.Chain

/-- A chain of isomorphisms of oriented bordisms over a single box, moved along the heights. -/
def move (p : (orientedKind n fun _ : Fin d => 0).Chain N l) (m : BoxMove d l) :
    (orientedKind n fun _ : Fin d => 0).Chain N l :=
  ⟨(m.intervals p.1.1, moveChainPoint m ⁻¹' p.1.2), by
    obtain ⟨r, σ, f, φ, φ', hf, hφ, hI, hG⟩ := p.2
    exact ⟨r, m.moveFamily σ, _, _, _, mem_move m hf, fun i => (hφ i).stretch m,
      congrArg m.intervals hI, (preimage_chainGraph m hφ).trans (congrArg _ hG)⟩⟩

/-- Moves commute with the choice of members. -/
theorem move_pull (p : (orientedKind n fun _ : Fin d => 0).Chain N l) (m : BoxMove d l)
    (α : Fin (N' + 1) → Fin (N + 1)) : (p.move m).pull α = (p.pull α).move m := by
  refine Subtype.ext (Prod.ext rfl (Set.ext fun z => ⟨?_, ?_⟩))
  · rintro ⟨w, hw, rfl⟩
    exact ⟨_, hw, rfl⟩
  · rintro ⟨w, hw, hwz⟩
    obtain ⟨w, rfl⟩ := moveChainPoint_surjective (m := m) w
    exact ⟨w, hw, moveChainPoint_injective (m := m) hwz⟩

end FamilyKind.Chain

end HigherBord
