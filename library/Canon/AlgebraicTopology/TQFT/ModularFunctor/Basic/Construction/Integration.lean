import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.Defs

noncomputable section
open CategoryTheory Geometry Geometry.SimplicialComplex Set Topology TensorProduct
open ExtendedSurface ModularFunctor.LabelSet

namespace DijkgraafWitten

variable (n : ℕ) [NeZero n]

namespace Integration
variable {A : Type} [AddCommGroup A] {X : Type} [TopologicalSpace X] {ι : Type}
  {W : ι → Set X} {f : ι → X → A}

/-- s ↦ s / 2 -/
def half (s : unitInterval) : unitInterval :=
  ⟨(s : ℝ) / 2, by constructor <;> linarith [s.2.1, s.2.2]⟩
/-- s ↦ (1 + s) / 2 -/
def up (s : unitInterval) : unitInterval :=
  ⟨(1 + (s : ℝ)) / 2, by constructor <;> linarith [s.2.1, s.2.2]⟩

lemma continuous_half : Continuous half :=
  Continuous.subtype_mk (by fun_prop) _
lemma continuous_up : Continuous up :=
  Continuous.subtype_mk (by fun_prop) _

lemma trans_half {a b c : X} (γ : Path a b) (δ : Path b c) (s : unitInterval) :
    (γ.trans δ) (half s) = γ s := by
  rw [Path.trans_apply, dif_pos (by simp only [half]; linarith [s.2.2])]
  congr 1; ext; simp only [half]; ring

lemma trans_up {a b c : X} (γ : Path a b) (δ : Path b c) (s : unitInterval) :
    (γ.trans δ) (up s) = δ s := by
  rw [Path.trans_apply]
  split_ifs with h
  · have hs : (s : ℝ) = 0 := by
      simp only [up] at h; linarith [s.2.1]
    have hs' : s = 0 := Subtype.ext hs
    subst hs'
    rw [δ.source]
    convert γ.target using 2
    ext; simp only [up, Set.Icc.coe_one, Set.Icc.coe_zero]; ring
  · congr 1; ext; simp only [up]; ring

/-- a primitive pulled back along a continuous reparametrisation -/
lemma isPot_comp {γ γ' : C(unitInterval, X)} {Φ : unitInterval → A} (hΦ : IsPot W f γ Φ)
    (r : unitInterval → unitInterval) (hr : Continuous r) (hγ : ∀ s, γ (r s) = γ' s) :
    IsPot W f γ' (Φ ∘ r) := by
  intro s i hs
  rw [← hγ s] at hs
  have h := (hr.tendsto s).eventually (hΦ (r s) i hs)
  filter_upwards [h] with s' hs'
  simp only [Function.comp_apply, ← hγ]
  exact hs'

/-- the value of the integral does not depend on the primitive -/
lemma diff_eq (h1 : PotEx A) (hW : LocPot W f) {γ : C(unitInterval, X)} {Φ Φ' : unitInterval → A}
    (hΦ : IsPot W f γ Φ) (hΦ' : IsPot W f γ Φ') : Φ 1 - Φ 0 = Φ' 1 - Φ' 0 := by
  have := ((h1 X ι W f hW γ).2 Φ Φ' hΦ hΦ' 1)
  rw [sub_eq_sub_iff_sub_eq_sub] at this
  exact this

/-- the integral of the local potentials along a path -/
def val (h1 : PotEx A) (hW : LocPot W f) {a b : X} (γ : Path a b) : A :=
  Classical.choose (h1 X ι W f hW γ.toContinuousMap).1 1 -
    Classical.choose (h1 X ι W f hW γ.toContinuousMap).1 0

lemma val_eq (h1 : PotEx A) (hW : LocPot W f) {a b : X} (γ : Path a b) {Φ : unitInterval → A}
    (hΦ : IsPot W f γ.toContinuousMap Φ) : val h1 hW γ = Φ 1 - Φ 0 :=
  diff_eq h1 hW (Classical.choose_spec (h1 X ι W f hW γ.toContinuousMap).1) hΦ

lemma val_trans (h1 : PotEx A) (hW : LocPot W f) {a b c : X} (γ : Path a b) (δ : Path b c) :
    val h1 hW (γ.trans δ) = val h1 hW γ + val h1 hW δ := by
  obtain ⟨Ψ, hΨ⟩ := (h1 X ι W f hW (γ.trans δ).toContinuousMap).1
  rw [val_eq h1 hW _ hΨ, val_eq h1 hW γ (isPot_comp hΨ half continuous_half (trans_half γ δ)),
    val_eq h1 hW δ (isPot_comp hΨ up continuous_up (trans_up γ δ))]
  have e1 : half 1 = up 0 := Subtype.ext (by simp [half, up])
  have e2 : half 0 = 0 := Subtype.ext (by simp [half])
  have e3 : up 1 = 1 := Subtype.ext (by simp [up])
  simp only [Function.comp_apply, e1, e2, e3]
  abel

lemma val_homotopic (h1 : PotEx A) (h2 : PotHtpy A) (hW : LocPot W f) {a b : X}
    {γ δ : Path a b} (hγδ : γ.Homotopic δ) : val h1 hW γ = val h1 hW δ := by
  obtain ⟨F⟩ := hγδ
  let H : C(unitInterval × unitInterval, X) := F.toContinuousMap
  have r0 : (⟨fun s => H (0, s), by fun_prop⟩ : C(unitInterval, X)) = γ.toContinuousMap :=
    ContinuousMap.ext fun s => F.apply_zero s
  have r1 : (⟨fun s => H (1, s), by fun_prop⟩ : C(unitInterval, X)) = δ.toContinuousMap :=
    ContinuousMap.ext fun s => F.apply_one s
  obtain ⟨Φ₀, hΦ₀⟩ := (h1 X ι W f hW γ.toContinuousMap).1
  obtain ⟨Φ₁, hΦ₁⟩ := (h1 X ι W f hW δ.toContinuousMap).1
  rw [val_eq h1 hW γ hΦ₀, val_eq h1 hW δ hΦ₁]
  refine h2 X ι W f hW H (fun t => ?_) (fun t => ?_) Φ₀ Φ₁ (r0 ▸ hΦ₀) (r1 ▸ hΦ₁)
  · show F (t, 0) = F (0, 0)
    rw [F.source, F.source]
  · show F (t, 1) = F (0, 1)
    rw [F.target, F.target]

/-- the cocycle integrating the local potentials -/
def integ (h1 : PotEx A) (h2 : PotHtpy A) (hW : LocPot W f) : Coc A X :=
  ⟨fun _ _ γ => val h1 hW γ, show IsCoc _ from
    ⟨fun γ δ => val_trans h1 hW γ δ, fun h => val_homotopic h1 h2 hW h⟩⟩

/-- on a path inside W i the local potential f i is a primitive -/
lemma isPot_small (hW : LocPot W f) {i : ι} {a b : X} (γ : Path a b) (hγ : range γ ⊆ W i) :
    IsPot W f γ.toContinuousMap (f i ∘ γ) := by
  intro s j hs
  obtain ⟨N, hN, hN'⟩ := hW.2.2 i j (γ s) ⟨hγ (mem_range_self s), hs⟩
  filter_upwards [(γ.continuous.tendsto s).eventually hN] with s' hs'
  have := hN' _ hs'
  simp only [Function.comp_apply, Path.coe_toContinuousMap]
  rw [sub_eq_sub_iff_sub_eq_sub] at this ⊢
  exact this

end Integration

namespace Integration
theorem integrate (A : Type) [AddCommGroup A] (h1 : PotEx A) (h2 : PotHtpy A) : Integrate A := by
  intro X _ ι W f hW
  refine ⟨integ h1 h2 hW, fun i a b γ hγ => ?_⟩
  show val h1 hW γ = _
  rw [val_eq h1 hW γ (isPot_small hW γ hγ)]
  simp

end Integration

end DijkgraafWitten
