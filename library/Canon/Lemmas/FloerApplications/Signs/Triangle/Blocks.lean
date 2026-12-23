/-
Changing a character only on classes that reach further points, to one on the blocks of a family.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.BetaComplement

/-!
# Characters and the blocks of the middle family

Let points meet every component of an open part `V` of the surface, for example of the complement
of the middle family of a triple, one basepoint in each.  A sign of the classes of one pair can be
multiplied by one that only depends on the multiplicities at the points, and is one where they are
all equal, so that it becomes one on every loop whose domain has one parity on each component.
Loops of two pairs of a triple with congruent domains are of this kind.

## Main definitions and results

* `FarFloer.Signs.HasBlockParity`: one parity on each connected set in `V`.
* `FarFloer.Signs.hasBlockParity_of_congruent`: congruent loops of two pairs have it.
* `FarFloer.Signs.exists_block_factor`: the factor.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.WhitneyPath FloerAnalysis
  FloerAnalysis.Orientation Manifold3

noncomputable section

namespace FarFloer.Signs

variable {S : Type*}

/-- Off the two families `F` has one parity on each connected subset of `V`. -/
def HasBlockParity [TopologicalSpace S] {d : ℕ} (A B : Fin d → Set S) (V : Set S) (F : S → ℤ) :
    Prop :=
  ∀ P : Set S, IsPreconnected P → P ⊆ V → ∀ p ∈ P ∩ offCurves A B, ∀ q ∈ P ∩ offCurves A B,
    (2 : ℤ) ∣ F p - F q

variable [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}

/-- **Loops with congruent domains** have one parity on each connected set off the middle
family. -/
theorem hasBlockParity_of_congruent {a b c : Fin d → Circle → S} (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hc : IsCurveFamily c)
    (hac : ((⋃ i, range (a i)) ∩ ⋃ i, range (c i)).Finite) {F F' : S → ℤ}
    (hF : ∀ p ∈ offCurves (range ∘ a) (range ∘ b), ∀ᶠ z in nhds p, F z = F p)
    (hF' : ∀ p ∈ offCurves (range ∘ b) (range ∘ c), ∀ᶠ z in nhds p, F' z = F' p) {k : ℤ}
    (h : ∀ p ∈ offTriple (range ∘ a) (range ∘ b) (range ∘ c), (2 : ℤ) ∣ F p - F' p - k) :
    HasBlockParity (range ∘ a) (range ∘ b) (⋃ i, range (b i))ᶜ F ∧
      HasBlockParity (range ∘ b) (range ∘ c) (⋃ i, range (b i))ᶜ F' := by
  refine ⟨fun P hP hPb p hp q hq => dvd_sub_of_congruent ha hb hc hac hF hF' h hP hPb hp hq,
    fun P hP hPb p hp q hq => ?_⟩
  rw [← offCurves_swap (a := b) (b := c)] at hp hq
  refine dvd_sub_of_congruent hc hb ha (inter_comm _ _ ▸ hac)
    (fun p hp => hF' p (offCurves_swap (a := b) (b := c) ▸ hp))
    (fun p hp => hF p (offCurves_swap (a := a) (b := b) ▸ hp)) (k := -k) (fun p hp => ?_)
    hP hPb hp hq
  have := h p ⟨offCurves_swap (a := a) (b := b) ▸ hp.2, offCurves_swap (a := b) (b := c) ▸ hp.1⟩
  omega

variable [Nonempty S]

/-- **The factor.**  Let `χ` be a sign of the classes that is one on loops whose domain has one
parity everywhere, and let the points `p` meet every component of `V`.  Some multiplicative sign
of the classes depends only on the domain up to a constant, is one where the multiplicities at the
points are equal and turns `χ` into one on loops with one parity on each component. -/
theorem exists_block_factor {A B : Fin d → Set S}
    {χ : ∀ ⦃x y : ↥(torus A ∩ torus B)⦄,
      WhitneyClass (torus A) (torus B) (x : SymmetricProductSpace S d) y → ℤˣ}
    (hχ : ∀ ⦃x y z : ↥(torus A ∩ torus B)⦄
      (φ : WhitneyClass (torus A) (torus B) (x : SymmetricProductSpace S d) y)
      (φ' : WhitneyClass (torus A) (torus B) (y : SymmetricProductSpace S d) z),
      χ (x := x) (y := z) (juxtapose φ φ') = χ φ * χ φ')
    (hone : ∀ (x : ↥(torus A ∩ torus B))
      (φ : WhitneyClass (torus A) (torus B) (x : SymmetricProductSpace S d) x) (F : S → ℤ) (e : ℤ),
      IsDomain A B φ F → (∀ p ∈ offCurves A B, (2 : ℤ) ∣ F p - e) → χ (x := x) (y := x) φ = 1)
    {V : Set S} (hV : offCurves A B ⊆ V) {ι : Type*} {p : ι → S} (hp : ∀ i, p i ∈ offCurves A B)
    (hcover : ∀ z ∈ V, ∃ i, p i ∈ connectedComponentIn V z) :
    ∃ κ : ∀ ⦃x y : ↥(torus A ∩ torus B)⦄,
        WhitneyClass (torus A) (torus B) (x : SymmetricProductSpace S d) y → ℤˣ,
      (∀ ⦃x y z : ↥(torus A ∩ torus B)⦄
        (φ : WhitneyClass (torus A) (torus B) (x : SymmetricProductSpace S d) y)
        (φ' : WhitneyClass (torus A) (torus B) (y : SymmetricProductSpace S d) z),
        κ (x := x) (y := z) (juxtapose φ φ') = κ φ * κ φ') ∧
      (∀ ⦃x y : ↥(torus A ∩ torus B)⦄
        (φ φ' : WhitneyClass (torus A) (torus B) (x : SymmetricProductSpace S d) y)
        (F F' : S → ℤ) (k : ℤ), IsDomain A B φ F → IsDomain A B φ' F' →
        (∀ q ∈ offCurves A B, F' q = F q + k) → κ φ' = κ φ) ∧
      (∀ ⦃x y : ↥(torus A ∩ torus B)⦄
        (φ : WhitneyClass (torus A) (torus B) (x : SymmetricProductSpace S d) y) (F : S → ℤ),
        IsDomain A B φ F → (∀ i j, F (p i) = F (p j)) → κ φ = 1) ∧
      ∀ (x : ↥(torus A ∩ torus B))
        (φ : WhitneyClass (torus A) (torus B) (x : SymmetricProductSpace S d) x) (F : S → ℤ),
        IsDomain A B φ F → HasBlockParity A B V F →
          χ (x := x) (y := x) φ * κ (x := x) (y := x) φ = 1 := by
  classical
  -- a parity at the points spreads to all regions
  have hspread : ∀ {F : S → ℤ} {e : ℤ}, HasBlockParity A B V F →
      (∀ i, (2 : ℤ) ∣ F (p i) - e) → ∀ z ∈ offCurves A B, (2 : ℤ) ∣ F z - e := by
    intro F e hF he z hz
    obtain ⟨i, hi⟩ := hcover z (hV hz)
    have h := hF _ isPreconnected_connectedComponentIn (connectedComponentIn_subset V z) z
      ⟨mem_connectedComponentIn (hV hz), hz⟩ (p i) ⟨hi, hp i⟩
    simpa using dvd_add h (he i)
  -- the sign at one representative of each joined set
  have hdata : ∀ x₀ : ↥(torus A ∩ torus B), ∃ G : (ι → ℤ) → ℤˣ,
      (∀ f h, G (f + h) = G f * G h) ∧ (∀ k : ℤ, G (fun _ => k) = 1) ∧
      ∀ (φ : WhitneyClass (torus A) (torus B) (x₀ : SymmetricProductSpace S d) x₀) (F : S → ℤ),
        IsDomain A B φ F → HasBlockParity A B V F → G (F ∘ p) = χ (x := x₀) (y := x₀) φ := by
    intro x₀
    let H : AddSubgroup (ι → ℤ) :=
      { carrier := {f | ∃ (φ : WhitneyClass (torus A) (torus B)
          (x₀ : SymmetricProductSpace S d) x₀) (F : S → ℤ),
          IsDomain A B φ F ∧ HasBlockParity A B V F ∧ F ∘ p = f}
        add_mem' := by
          rintro _ _ ⟨φ, F, hF, hF2, rfl⟩ ⟨φ', F', hF', hF2', rfl⟩
          refine ⟨_, F + F', isDomain_juxtapose x₀.2 x₀.2 x₀.2 hF hF',
            fun P hP hPV z hz w hw => ?_, rfl⟩
          simpa [add_sub_add_comm] using
            dvd_add (hF2 P hP hPV z hz w hw) (hF2' P hP hPV z hz w hw)
        zero_mem' := ⟨_, 0, isDomain_refl x₀.2, fun _ _ _ _ _ _ _ => by simp, rfl⟩
        neg_mem' := by
          rintro _ ⟨φ, F, hF, hF2, rfl⟩
          obtain ⟨ψ, -, hψ⟩ := exists_inverse x₀.2 x₀.2 φ
          refine ⟨ψ, -F, hψ F hF, fun P hP hPV z hz w hw => ?_, rfl⟩
          simpa [neg_add_eq_sub] using dvd_neg.2 (hF2 P hP hPV z hz w hw) }
    choose φ₀ F₀ hF₀ hb₀ he₀ using fun f : H => f.2
    have hsame : ∀ (f : H) (φ : WhitneyClass (torus A) (torus B)
        (x₀ : SymmetricProductSpace S d) x₀) (F : S → ℤ),
        IsDomain A B φ F → HasBlockParity A B V F → F ∘ p = f →
          χ (x := x₀) (y := x₀) φ = χ (x := x₀) (y := x₀) (φ₀ f) := by
      intro f φ F hF hF2 he
      obtain ⟨ψ, hψe, hψ⟩ := exists_inverse x₀.2 x₀.2 (φ₀ f)
      have h1 : χ (x := x₀) (y := x₀) (φ₀ f) * χ (x := x₀) (y := x₀) ψ = 1 := by
        rw [← hχ, hψe]
        exact character_refl hχ x₀
      have h2 : χ (x := x₀) (y := x₀) φ * χ (x := x₀) (y := x₀) ψ = 1 := by
        rw [← hχ]
        refine hone x₀ _ _ 0 (isDomain_juxtapose x₀.2 x₀.2 x₀.2 hF (hψ _ (hF₀ f)))
          (hspread (fun P hP hPV z hz w hw => ?_) fun i => ?_)
        · have := hF2 P hP hPV z hz w hw
          have := hb₀ f P hP hPV z hz w hw
          simp only [Pi.add_apply, Pi.neg_apply]
          omega
        · have := congrFun (he.trans (he₀ f).symm) i
          simp only [Function.comp_apply] at this
          simp [this]
      exact mul_right_cancel (h2.trans h1.symm)
    have hmul : ∀ f h : H, χ (x := x₀) (y := x₀) (φ₀ (f + h)) =
        χ (x := x₀) (y := x₀) (φ₀ f) * χ (x := x₀) (y := x₀) (φ₀ h) := fun f h => by
      refine (hsame (f + h) _ _ (isDomain_juxtapose x₀.2 x₀.2 x₀.2 (hF₀ f) (hF₀ h))
        (fun P hP hPV z hz w hw => ?_) ?_).symm.trans (hχ _ _)
      · simpa [add_sub_add_comm] using
          dvd_add (hb₀ f P hP hPV z hz w hw) (hb₀ h P hP hPV z hz w hw)
      · show F₀ f ∘ p + F₀ h ∘ p = _
        rw [he₀ f, he₀ h, AddSubgroup.coe_add]
    obtain ⟨G, hG, hG1, hGH, -⟩ := exists_common_extension H (⊥ : AddSubgroup (ι → ℤ))
      (fun f => χ (x := x₀) (y := x₀) (φ₀ f)) (fun _ => 1) hmul
      (fun _ _ => (one_mul 1).symm) fun f h k hfk =>
        hone x₀ _ _ k (hF₀ f) <| hspread (hb₀ f) fun i => by
          have := hfk i
          rw [← he₀ f, AddSubgroup.mem_bot.1 h.2] at this
          simpa using this
    exact ⟨G, hG, hG1, fun φ F hF hF2 =>
      (hGH ⟨_, φ, F, hF, hF2, rfl⟩).trans (hsame ⟨_, φ, F, hF, hF2, rfl⟩ φ F hF hF2 rfl).symm⟩
  choose G hG hG1 hGχ using hdata
  choose dom hdom using fun (x y : ↥(torus A ∩ torus B))
    (φ : WhitneyClass (torus A) (torus B) (x : SymmetricProductSpace S d) y) => exists_isDomain φ
  let r : ↥(torus A ∩ torus B) → ↥(torus A ∩ torus B) := fun x =>
    (Quotient.mk (joinedSetoid A B) x).out
  have hr : ∀ {x y : ↥(torus A ∩ torus B)},
      WhitneyClass (torus A) (torus B) (x : SymmetricProductSpace S d) y → r x = r y := fun φ =>
    congrArg Quotient.out (Quotient.sound (s := joinedSetoid A B) ⟨φ⟩)
  refine ⟨fun x y φ => G (r x) (dom x y φ ∘ p), fun x y z φ φ' => ?_,
    fun x y φ φ' F F' k hF hF' he => ?_, fun x y φ F hF he => ?_, fun x φ F hF hF2 => ?_⟩
  · show G _ _ = G _ _ * G _ _
    rw [← hr φ, ← hG]
    exact congrArg _ (funext fun i => (hdom x z _).eqOn
      (isDomain_juxtapose x.2 y.2 z.2 (hdom x y φ) (hdom y z φ')) (hp i))
  · show G _ _ = G _ _
    rw [show dom x y φ' ∘ p = dom x y φ ∘ p + fun _ => k from funext fun i => by
      rw [Pi.add_apply, Function.comp_apply, Function.comp_apply, (hdom x y φ').eqOn hF' (hp i),
        he _ (hp i), (hdom x y φ).eqOn hF (hp i)], hG, hG1, mul_one]
  · show G _ _ = 1
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨j⟩⟩
    · rw [show dom x y φ ∘ p = fun _ => (0 : ℤ) from funext fun i => hι.elim i]
      exact hG1 _ 0
    · rw [show dom x y φ ∘ p = fun _ => F (p j) from funext fun i =>
        ((hdom x y φ).eqOn hF (hp i)).trans (he i j)]
      exact hG1 _ _
  · obtain ⟨η⟩ : Nonempty (WhitneyClass (torus A) (torus B)
        (r x : SymmetricProductSpace S d) x) :=
      Quotient.exact (Quotient.out_eq (Quotient.mk (joinedSetoid A B) x))
    obtain ⟨θ, hθe, hθ⟩ := exists_inverse (r x).2 x.2 η
    obtain ⟨E, hE⟩ := exists_isDomain η
    have hloop : IsDomain A B (juxtapose (juxtapose η φ) θ) F :=
      fun z hz n => by
        have h := isDomain_juxtapose (r x).2 x.2 (r x).2
          (isDomain_juxtapose (r x).2 x.2 x.2 hE hF) (hθ _ hE) z hz n
        simpa using h
    have hηθ : χ η * χ θ = 1 := by
      rw [← hχ, hθe]
      exact character_refl hχ _
    show χ (x := x) (y := x) φ * G (r x) (dom x x φ ∘ p) = 1
    rw [show dom x x φ ∘ p = F ∘ p from funext fun i => (hdom x x φ).eqOn hF (hp i),
      hGχ (r x) _ F hloop hF2, hχ, hχ, show χ η * χ φ * χ θ = χ φ * (χ η * χ θ) by ac_rfl, hηθ,
      mul_one, Int.units_mul_self]

end FarFloer.Signs
