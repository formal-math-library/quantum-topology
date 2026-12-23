/-
Signs of classes of discs and triangles that extend two given characters of classes of discs.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Domain
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.DomainsCharacter
import Canon.Lemmas.FloerAnalysis.TRI.TriangleMultiplicity

/-!
# Characters of a triple of tori

Let a multiplicative sign be given on the classes of discs of the first and of the second pair of
a triple.  If they agree on loops whose domains are congruent modulo two up to a constant off the
three families, and the third corner of a triangle determines the other two up to joining, then
there are signs on the classes of the third pair and of triangles which turn splicing at the
three vertices into multiplication.  They are read from the domains by one character for each
class of third corners.

## Main results

* `FarFloer.Signs.exists_triangle_characters`: the signs.
* `FarFloer.Signs.exists_triangle_characters_converse`: the same from the last two pairs.
-/

open Set HeegaardFloer HeegaardFloer.WhitneyPath FloerAnalysis FloerAnalysis.Orientation

noncomputable section

namespace FarFloer.Signs

/-- Two multiplicative signs on subgroups of integer functions that agree where the functions are
congruent modulo two up to a constant extend to one sign that is one on constants. -/
theorem exists_common_extension {Ω : Type*} (A B : AddSubgroup (Ω → ℤ)) (gA : A → ℤˣ)
    (gB : B → ℤˣ) (hA : ∀ f h, gA (f + h) = gA f * gA h) (hB : ∀ f h, gB (f + h) = gB f * gB h)
    (hmeet : ∀ (f : A) (h : B) (k : ℤ), (∀ p, (2 : ℤ) ∣ (f : Ω → ℤ) p - (h : Ω → ℤ) p - k) →
      gA f = gB h) :
    ∃ G : (Ω → ℤ) → ℤˣ, (∀ f h, G (f + h) = G f * G h) ∧ (∀ k : ℤ, G (fun _ => k) = 1) ∧
      (∀ f : A, G f = gA f) ∧ ∀ h : B, G h = gB h := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let res : (Ω → ℤ) →+ (Ω → ZMod 2) :=
    AddMonoidHom.mk' (fun f p => (f p : ZMod 2)) fun f h => funext fun p => by simp
  let Φ : (A × B) × ℤ →+ (Ω → ZMod 2) := res.comp <| AddMonoidHom.mk'
    (fun q => (q.1.1 : Ω → ℤ) + (q.1.2 : Ω → ℤ) + fun _ => q.2) fun q q' => funext fun p => by
      simp only [Prod.fst_add, Prod.snd_add, AddSubgroup.coe_add, Pi.add_apply]
      ring
  let φ : (A × B) × ℤ →+ ZMod 2 :=
    AddMonoidHom.mk' (fun q => signBit (gA q.1.1) + signBit (gB q.1.2)) fun q q' => by
      simp only [Prod.fst_add, Prod.snd_add, hA, hB, signBit_mul]
      abel
  have hker : Φ.rangeRestrict.ker ≤ φ.ker := by
    rintro ⟨⟨f, h⟩, k⟩ he
    rw [AddMonoidHom.ker_rangeRestrict] at he
    have hdvd : ∀ p, (2 : ℤ) ∣ (f : Ω → ℤ) p - ((-h : B) : Ω → ℤ) p - -k := fun p => by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1
        (congrFun (show Φ ((f, h), k) = 0 from he) p)
      simpa [sub_eq_add_neg] using this
    have h0 : gB 0 = 1 := by simpa using hB 0 0
    have hneg : gB (-h) = gB h := by
      have := hB (-h) h
      rw [neg_add_cancel, h0] at this
      rw [← mul_right_inj (gB (-h)), Int.units_mul_self, ← this]
    show signBit (gA f) + signBit (gB h) = 0
    rw [hmeet f (-h) (-k) hdvd, hneg]
    exact CharTwo.add_self_eq_zero _
  let φ' : Φ.range →+ ZMod 2 :=
    Φ.rangeRestrict.liftOfSurjective Φ.rangeRestrict_surjective ⟨φ, hker⟩
  let W : Submodule (ZMod 2) (Ω → ZMod 2) := AddSubgroup.toZModSubmodule 2 Φ.range
  let φ₂ : W →+ ZMod 2 :=
    AddMonoidHom.mk' (fun w => φ' ⟨w.1, w.2⟩) fun v w => map_add φ' ⟨v.1, v.2⟩ ⟨w.1, w.2⟩
  obtain ⟨L, hL⟩ := LinearMap.exists_extend (K := ZMod 2) (φ₂.toZModLinearMap 2)
  have hval : ∀ q, L (Φ q) = φ q := fun q => by
    have e := LinearMap.congr_fun hL ⟨Φ q, ⟨q, rfl⟩⟩
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at e
    rw [e]
    show φ' (Φ.rangeRestrict q) = φ q
    rw [AddMonoidHom.liftOfRightInverse_comp_apply]
  have h0A : gA 0 = 1 := by simpa using hA 0 0
  have h0B : gB 0 = 1 := by simpa using hB 0 0
  refine ⟨fun f => bitSign (L (res f)), fun f h => ?_, fun k => ?_, fun f => ?_, fun h => ?_⟩
  · show bitSign _ = _
    rw [map_add, map_add, bitSign_add]
  · have e := hval ((0, 0), k)
    rw [show Φ ((0, 0), k) = res (fun _ => k) from congrArg res (funext fun p => by simp)] at e
    simp [e, φ, h0A, h0B, signBit, bitSign]
  · have e := hval ((f, 0), 0)
    rw [show Φ ((f, 0), 0) = res f from congrArg res (funext fun p => by simp)] at e
    simp [e, φ, h0B, show signBit 1 = 0 from rfl, bitSign_signBit]
  · have e := hval ((0, h), 0)
    rw [show Φ ((0, h), 0) = res h from congrArg res (funext fun p => by simp)] at e
    simp [e, φ, h0A, show signBit 1 = 0 from rfl, bitSign_signBit]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Set S}

/-- The points off the three families. -/
def offTriple (a b c : Fin d → Set S) : Set S :=
  offCurves a b ∩ offCurves b c

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- Off the three families is off each pair. -/
theorem offTriple_subset : offTriple a b c ⊆ offCurves a b ∧ offTriple a b c ⊆ offCurves b c ∧
    offTriple a b c ⊆ offCurves a c := by
  refine ⟨inter_subset_left, inter_subset_right, fun p hp => ?_⟩
  simp only [offTriple, offCurves, mem_inter_iff, mem_compl_iff, mem_union, not_or] at hp ⊢
  exact ⟨hp.1.1, hp.2.2⟩

/-- The class of the constant disc at a generator has domain zero. -/
theorem isDomain_refl {x : SymmetricProductSpace S d} (hx : x ∈ torus a ∩ torus b) :
    IsDomain a b ((classEquiv hx hx).symm (Path.Homotopic.Quotient.refl _)) 0 := by
  obtain ⟨g, hg⟩ := exists_isDomain (a := a) (b := b)
    ((classEquiv hx hx).symm (Path.Homotopic.Quotient.refl _))
  have h := isDomain_juxtapose hx hx hx hg hg
  rw [(juxtapose_refl hx hx _).1] at h
  intro p hp n
  have := h.eqOn hg hp
  rw [Pi.add_apply] at this
  rw [hg p hp n, show g p = 0 by linarith, Pi.zero_apply]

/-- Every class has an inverse, with the opposite domain. -/
theorem exists_inverse {x y : SymmetricProductSpace S d} (hx : x ∈ torus a ∩ torus b)
    (hy : y ∈ torus a ∩ torus b) (φ : WhitneyClass (torus a) (torus b) x y) :
    ∃ ψ : WhitneyClass (torus a) (torus b) y x,
      juxtapose φ ψ = (classEquiv hx hx).symm (Path.Homotopic.Quotient.refl _) ∧
        ∀ f, IsDomain a b φ f → IsDomain a b ψ (-f) := by
  have he : juxtapose φ ((classEquiv hy hx).symm (classEquiv hx hy φ).symm) =
      (classEquiv hx hx).symm (Path.Homotopic.Quotient.refl _) := by
    rw [Equiv.eq_symm_apply, classEquiv_juxtapose hx hy hx, Equiv.apply_symm_apply,
      Path.Homotopic.Quotient.trans_symm]
  refine ⟨_, he, fun f hf p hp n => ?_⟩
  obtain ⟨g, hg⟩ := exists_isDomain ((classEquiv hy hx).symm (classEquiv hx hy φ).symm)
  have := (he ▸ isDomain_juxtapose hx hy hx hf hg).eqOn (isDomain_refl hx) hp
  rw [hg p hp n, show g p = (-f) p by simp only [Pi.add_apply, Pi.zero_apply] at this
                                      simp only [Pi.neg_apply]; linarith]

variable {χ : ∀ ⦃x y : ↥(torus a ∩ torus b)⦄,
  WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y → ℤˣ}

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- A character is one on constant discs. -/
theorem character_refl
    (hχ : ∀ ⦃x y z : ↥(torus a ∩ torus b)⦄
      (φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y)
      (φ' : WhitneyClass (torus a) (torus b) (y : SymmetricProductSpace S d) z),
      χ (x := x) (y := z) (juxtapose φ φ') = χ φ * χ φ')
    (x : ↥(torus a ∩ torus b)) :
    χ (x := x) (y := x) ((classEquiv x.2 x.2).symm (Path.Homotopic.Quotient.refl _)) = 1 := by
  have h := hχ (x := x) (y := x) (z := x)
    ((classEquiv x.2 x.2).symm (Path.Homotopic.Quotient.refl _))
    ((classEquiv x.2 x.2).symm (Path.Homotopic.Quotient.refl _))
  rw [(juxtapose_refl x.2 x.2 _).1] at h
  exact mul_eq_left.1 h.symm

/-- **The loops at a generator** give a subgroup of functions with a sign, and the sign of every
class between generators joined to it is then read from its domain, changed at the generators. -/
theorem exists_loop_sign
    (hχ : ∀ ⦃x y z : ↥(torus a ∩ torus b)⦄
      (φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y)
      (φ' : WhitneyClass (torus a) (torus b) (y : SymmetricProductSpace S d) z),
      χ (x := x) (y := z) (juxtapose φ φ') = χ φ * χ φ')
    {U : Set S} (x₀ : ↥(torus a ∩ torus b))
    (hzero : ∀ (φ : WhitneyClass (torus a) (torus b) (x₀ : SymmetricProductSpace S d) x₀) F,
      IsDomain a b φ F → (∀ p ∈ U, F p = 0) → χ (x := x₀) (y := x₀) φ = 1) :
    ∃ (A : AddSubgroup (↥U → ℤ)) (g : A → ℤˣ), (∀ f h, g (f + h) = g f * g h) ∧
      (∀ f : A, ∃ (φ : WhitneyClass (torus a) (torus b) (x₀ : SymmetricProductSpace S d) x₀)
          (F : S → ℤ),
        IsDomain a b φ F ∧ (fun p : ↥U => F p) = f ∧ χ (x := x₀) (y := x₀) φ = g f) ∧
      ∀ G : (↥U → ℤ) → ℤˣ, (∀ f h, G (f + h) = G f * G h) → (∀ f : A, G f = g f) →
        ∃ k : ↥(torus a ∩ torus b) → ℤˣ, ∀ (x y : ↥(torus a ∩ torus b))
          (φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y) (F : S → ℤ),
          Nonempty (WhitneyClass (torus a) (torus b) (x₀ : SymmetricProductSpace S d) x) →
          IsDomain a b φ F → χ φ = k x * k y * G (fun p : ↥U => F p) := by
  classical
  let A : AddSubgroup (↥U → ℤ) :=
    { carrier := {f | ∃ (φ : WhitneyClass (torus a) (torus b) (x₀ : SymmetricProductSpace S d) x₀)
        (F : S → ℤ), IsDomain a b φ F ∧ (fun p : ↥U => F p) = f}
      add_mem' := by
        rintro _ _ ⟨φ, F, hF, rfl⟩ ⟨φ', F', hF', rfl⟩
        exact ⟨_, F + F', isDomain_juxtapose x₀.2 x₀.2 x₀.2 hF hF', rfl⟩
      zero_mem' := ⟨_, 0, isDomain_refl x₀.2, rfl⟩
      neg_mem' := by
        rintro _ ⟨φ, F, hF, rfl⟩
        obtain ⟨ψ, -, hψ⟩ := exists_inverse x₀.2 x₀.2 φ
        exact ⟨ψ, -F, hψ F hF, rfl⟩ }
  choose φ₀ F₀ hF₀ he₀ using fun f : A => f.2
  have hsame : ∀ (f : A) (φ : WhitneyClass (torus a) (torus b) (x₀ : SymmetricProductSpace S d) x₀)
      (F : S → ℤ), IsDomain a b φ F → (fun p : ↥U => F p) = f →
        χ (x := x₀) (y := x₀) φ = χ (x := x₀) (y := x₀) (φ₀ f) := by
    intro f φ F hF he
    obtain ⟨ψ, hψe, hψ⟩ := exists_inverse x₀.2 x₀.2 (φ₀ f)
    have h1 : χ (x := x₀) (y := x₀) (φ₀ f) * χ (x := x₀) (y := x₀) ψ = 1 := by
      rw [← hχ, hψe]
      exact character_refl hχ x₀
    have h2 : χ (x := x₀) (y := x₀) φ * χ (x := x₀) (y := x₀) ψ = 1 := by
      rw [← hχ]
      refine hzero _ _ (isDomain_juxtapose x₀.2 x₀.2 x₀.2 hF (hψ _ (hF₀ f))) fun p hp => ?_
      have := congrFun (he.trans (he₀ f).symm) ⟨p, hp⟩
      simp only [Pi.add_apply, Pi.neg_apply] at this ⊢
      linarith
    exact mul_right_cancel (h2.trans h1.symm)
  refine ⟨A, fun f => χ (x := x₀) (y := x₀) (φ₀ f), fun f h => ?_,
    fun f => ⟨φ₀ f, F₀ f, hF₀ f, he₀ f, rfl⟩, fun G hG hGg => ?_⟩
  · refine (hsame (f + h) _ _ (isDomain_juxtapose x₀.2 x₀.2 x₀.2 (hF₀ f) (hF₀ h)) ?_).symm.trans
      (hχ _ _)
    show (fun p : ↥U => F₀ f p) + (fun p : ↥U => F₀ h p) = _
    rw [he₀ f, he₀ h, AddSubgroup.coe_add]
  -- the change at the generators joined to `x₀`
  choose dom hdom using fun (x : ↥(torus a ∩ torus b))
    (η : WhitneyClass (torus a) (torus b) (x₀ : SymmetricProductSpace S d) x) => exists_isDomain η
  let k : ↥(torus a ∩ torus b) → ℤˣ := fun x =>
    if h : Nonempty (WhitneyClass (torus a) (torus b) (x₀ : SymmetricProductSpace S d) x) then
      χ h.some * G (fun p : ↥U => dom x h.some p) else 1
  refine ⟨k, fun x y φ F hx hF => ?_⟩
  have hy : Nonempty (WhitneyClass (torus a) (torus b) (x₀ : SymmetricProductSpace S d) y) :=
    ⟨juxtapose hx.some φ⟩
  simp only [k, dif_pos hx, dif_pos hy]
  obtain ⟨ψ, hψe, hψ⟩ := exists_inverse x₀.2 y.2 hy.some
  have hinv : χ ψ = χ hy.some := by
    have h : χ hy.some * χ ψ = 1 := by
      rw [← hχ, hψe]
      exact character_refl hχ x₀
    calc χ ψ = χ hy.some * (χ hy.some * χ ψ) := by
          rw [← mul_assoc, Int.units_mul_self, one_mul]
      _ = χ hy.some := by rw [h, mul_one]
  have hloop := isDomain_juxtapose x₀.2 y.2 x₀.2
    (isDomain_juxtapose x₀.2 x.2 y.2 (hdom x hx.some) hF) (hψ _ (hdom y hy.some))
  have hmem : (fun p : ↥U => (dom x hx.some + F + -dom y hy.some) p) ∈ A := ⟨_, _, hloop, rfl⟩
  have key := (hGg ⟨_, hmem⟩).trans (hsame ⟨_, hmem⟩ _ _ hloop rfl).symm
  rw [hχ, hχ, hinv] at key
  have hsplit : G (fun p : ↥U => (dom x hx.some + F + -dom y hy.some) p) =
      G (fun p : ↥U => dom x hx.some p) * G (fun p : ↥U => F p) *
        G (fun p : ↥U => dom y hy.some p) := by
    have h0 : G 0 = 1 := by simpa using hG 0 0
    have hn : G (-(fun p : ↥U => dom y hy.some p)) = G (fun p : ↥U => dom y hy.some p) := by
      have h := hG (-(fun p : ↥U => dom y hy.some p)) (fun p : ↥U => dom y hy.some p)
      rw [neg_add_cancel, h0] at h
      rw [← mul_right_inj (G (-(fun p : ↥U => dom y hy.some p))), Int.units_mul_self, ← h]
    rw [← hn, ← hG, ← hG]
    rfl
  rw [hsplit] at key
  -- every sign squares to one
  calc χ φ = χ hx.some * (χ hx.some * χ φ * χ hy.some) * χ hy.some := by
        simp only [← mul_assoc, Int.units_mul_self, one_mul]
        rw [mul_assoc, Int.units_mul_self, mul_one]
    _ = _ := by
        rw [← key]
        ac_rfl

/-- **A common sign of two pairs.**  Let two multiplicative signs agree on loops with congruent
domains on `U` and let the pairs of generators in `Good` be joined.  One character of functions on
`U` reads both signs at all classes that end in such a pair, up to signs of the generators. -/
theorem exists_common_signs {a' b' : Fin d → Set S} {U : Set S}
    {χ' : ∀ ⦃x y : ↥(torus a' ∩ torus b')⦄,
      WhitneyClass (torus a') (torus b') (x : SymmetricProductSpace S d) y → ℤˣ}
    (hχ : ∀ ⦃x y z : ↥(torus a ∩ torus b)⦄
      (φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y)
      (φ' : WhitneyClass (torus a) (torus b) (y : SymmetricProductSpace S d) z),
      χ (x := x) (y := z) (juxtapose φ φ') = χ φ * χ φ')
    (hχ' : ∀ ⦃x y z : ↥(torus a' ∩ torus b')⦄
      (φ : WhitneyClass (torus a') (torus b') (x : SymmetricProductSpace S d) y)
      (φ' : WhitneyClass (torus a') (torus b') (y : SymmetricProductSpace S d) z),
      χ' (x := x) (y := z) (juxtapose φ φ') = χ' φ * χ' φ')
    (hmeet : ∀ (x : ↥(torus a ∩ torus b)) (y : ↥(torus a' ∩ torus b'))
      (φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) x)
      (φ' : WhitneyClass (torus a') (torus b') (y : SymmetricProductSpace S d) y)
      (F F' : S → ℤ) (k : ℤ), IsDomain a b φ F → IsDomain a' b' φ' F' →
      (∀ p ∈ U, (2 : ℤ) ∣ F p - F' p - k) → χ (x := x) (y := x) φ = χ' (x := y) (y := y) φ')
    (Good : ↥(torus a ∩ torus b) → ↥(torus a' ∩ torus b') → Prop)
    (hjoin : ∀ ⦃x x' y y'⦄, Good x y → Good x' y' →
      Nonempty (WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) x') ∧
        Nonempty (WhitneyClass (torus a') (torus b') (y : SymmetricProductSpace S d) y')) :
    ∃ (G : (↥U → ℤ) → ℤˣ) (k : ↥(torus a ∩ torus b) → ℤˣ) (l : ↥(torus a' ∩ torus b') → ℤˣ),
      (∀ f h, G (f + h) = G f * G h) ∧ (∀ n : ℤ, G (fun _ => n) = 1) ∧
      ∀ x y, Good x y →
        (∀ (x' : ↥(torus a ∩ torus b))
          (φ : WhitneyClass (torus a) (torus b) (x' : SymmetricProductSpace S d) x) (F : S → ℤ),
          IsDomain a b φ F → χ φ = k x' * k x * G (fun p => F p)) ∧
        ∀ (y' : ↥(torus a' ∩ torus b'))
          (φ : WhitneyClass (torus a') (torus b') (y' : SymmetricProductSpace S d) y) (F : S → ℤ),
          IsDomain a' b' φ F → χ' φ = l y' * l y * G (fun p => F p) := by
  by_cases hq : ∃ x y, Good x y
  swap
  · exact ⟨fun _ => 1, fun _ => 1, fun _ => 1, fun _ _ => (one_mul 1).symm, fun _ => rfl,
      fun x y h => absurd ⟨x, y, h⟩ hq⟩
  obtain ⟨x₀, y₀, hgood⟩ := hq
  obtain ⟨A, gA, hgA, hA, hA'⟩ := exists_loop_sign hχ (U := U) x₀ fun φ F hF h0 =>
    (hmeet x₀ y₀ φ _ F 0 0 hF (isDomain_refl y₀.2) fun p hp => by simp [h0 p hp]).trans
      (character_refl hχ' y₀)
  obtain ⟨B, gB, hgB, hB, hB'⟩ := exists_loop_sign hχ' (U := U) y₀ fun φ F hF h0 =>
    (hmeet x₀ y₀ _ φ 0 F 0 (isDomain_refl x₀.2) hF fun p hp => by simp [h0 p hp]).symm.trans
      (character_refl hχ x₀)
  obtain ⟨G, hG, hG1, hGA, hGB⟩ := exists_common_extension A B gA gB hgA hgB fun f h n hn => by
    obtain ⟨φ, F, hF, hFe, hφ⟩ := hA f
    obtain ⟨φ', F', hF', hFe', hφ'⟩ := hB h
    rw [← hφ, ← hφ']
    exact hmeet x₀ y₀ φ φ' F F' n hF hF' fun p hp => by
      have := hn ⟨p, hp⟩
      rwa [← hFe, ← hFe'] at this
  obtain ⟨k, hk⟩ := hA' G hG hGA
  obtain ⟨l, hl⟩ := hB' G hG hGB
  refine ⟨G, k, l, hG, hG1, fun x y h => ?_⟩
  obtain ⟨⟨η⟩, ⟨θ⟩⟩ := hjoin hgood h
  refine ⟨fun x' φ F hF => ?_, fun y' φ F hF => ?_⟩
  · obtain ⟨ι, -, -⟩ := exists_inverse x'.2 x.2 φ
    exact hk x' x φ F ⟨juxtapose η ι⟩ hF
  · obtain ⟨ι, -, -⟩ := exists_inverse y'.2 y.2 φ
    exact hl y' y φ F ⟨juxtapose θ ι⟩ hF

variable {χab : ∀ ⦃x y : ↥(torus a ∩ torus b)⦄,
    WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y → ℤˣ}
  {χbc : ∀ ⦃x y : ↥(torus b ∩ torus c)⦄,
    WhitneyClass (torus b) (torus c) (x : SymmetricProductSpace S d) y → ℤˣ}

/-- Joined generators, as a setoid. -/
def joinedSetoid (a c : Fin d → Set S) : Setoid ↥(torus a ∩ torus c) where
  r v v' := Nonempty (WhitneyClass (torus a) (torus c) (v : SymmetricProductSpace S d) v')
  iseqv := ⟨fun v => ⟨(classEquiv v.2 v.2).symm (Path.Homotopic.Quotient.refl _)⟩,
    fun {v v'} h => ⟨(classEquiv v'.2 v.2).symm (classEquiv v.2 v'.2 h.some).symm⟩,
    fun h h' => ⟨juxtapose h.some h'.some⟩⟩

/-- **The signs of the third pair and of triangles.** -/
theorem exists_triangle_characters
    (hab : ∀ ⦃x y z : ↥(torus a ∩ torus b)⦄
      (φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y)
      (φ' : WhitneyClass (torus a) (torus b) (y : SymmetricProductSpace S d) z),
      χab (x := x) (y := z) (juxtapose φ φ') = χab φ * χab φ')
    (hbc : ∀ ⦃x y z : ↥(torus b ∩ torus c)⦄
      (φ : WhitneyClass (torus b) (torus c) (x : SymmetricProductSpace S d) y)
      (φ' : WhitneyClass (torus b) (torus c) (y : SymmetricProductSpace S d) z),
      χbc (x := x) (y := z) (juxtapose φ φ') = χbc φ * χbc φ')
    (hmeet : ∀ (x : ↥(torus a ∩ torus b)) (y : ↥(torus b ∩ torus c))
      (φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) x)
      (φ' : WhitneyClass (torus b) (torus c) (y : SymmetricProductSpace S d) y)
      (F F' : S → ℤ) (k : ℤ), IsDomain a b φ F → IsDomain b c φ' F' →
      (∀ p ∈ offTriple a b c, (2 : ℤ) ∣ F p - F' p - k) →
      χab (x := x) (y := x) φ = χbc (x := y) (y := y) φ')
    (hjoin : ∀ ⦃x x' : ↥(torus a ∩ torus b)⦄ ⦃y y' : ↥(torus b ∩ torus c)⦄
      ⦃v v' : ↥(torus a ∩ torus c)⦄,
      TriangleClass (torus a) (torus b) (torus c) (x : SymmetricProductSpace S d) y v →
      TriangleClass (torus a) (torus b) (torus c) (x' : SymmetricProductSpace S d) y' v' →
      Nonempty (WhitneyClass (torus a) (torus c) (v : SymmetricProductSpace S d) v') →
        Nonempty (WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) x') ∧
          Nonempty (WhitneyClass (torus b) (torus c) (y : SymmetricProductSpace S d) y')) :
    ∃ (χac : ∀ ⦃v v' : ↥(torus a ∩ torus c)⦄,
        WhitneyClass (torus a) (torus c) (v : SymmetricProductSpace S d) v' → ℤˣ)
      (ε : ∀ ⦃x : ↥(torus a ∩ torus b)⦄ ⦃y : ↥(torus b ∩ torus c)⦄ ⦃v : ↥(torus a ∩ torus c)⦄,
        TriangleClass (torus a) (torus b) (torus c) (x : SymmetricProductSpace S d) y v → ℤˣ),
      (∀ ⦃u v w : ↥(torus a ∩ torus c)⦄
        (φ : WhitneyClass (torus a) (torus c) (u : SymmetricProductSpace S d) v)
        (φ' : WhitneyClass (torus a) (torus c) (v : SymmetricProductSpace S d) w),
        χac (v := u) (v' := w) (juxtapose φ φ') = χac φ * χac φ') ∧
      (∀ ⦃v v' : ↥(torus a ∩ torus c)⦄
        (φ φ' : WhitneyClass (torus a) (torus c) (v : SymmetricProductSpace S d) v')
        (F F' : S → ℤ) (k : ℤ), IsDomain a c φ F → IsDomain a c φ' F' →
        (∀ p ∈ offCurves a c, F' p = F p + k) → χac φ' = χac φ) ∧
      (∀ ⦃x' x : ↥(torus a ∩ torus b)⦄ ⦃y : ↥(torus b ∩ torus c)⦄ ⦃v : ↥(torus a ∩ torus c)⦄
        (φ : WhitneyClass (torus a) (torus b) (x' : SymmetricProductSpace S d) x)
        (ψ : TriangleClass (torus a) (torus b) (torus c) (x : SymmetricProductSpace S d) y v),
        ε (x := x') (y := y) (v := v) (spliceFirst φ ψ) = χab φ * ε ψ) ∧
      (∀ ⦃x : ↥(torus a ∩ torus b)⦄ ⦃y' y : ↥(torus b ∩ torus c)⦄ ⦃v : ↥(torus a ∩ torus c)⦄
        (φ : WhitneyClass (torus b) (torus c) (y' : SymmetricProductSpace S d) y)
        (ψ : TriangleClass (torus a) (torus b) (torus c) (x : SymmetricProductSpace S d) y v),
        ε (x := x) (y := y') (v := v) (spliceSecond φ ψ) = χbc φ * ε ψ) ∧
      ∀ ⦃x : ↥(torus a ∩ torus b)⦄ ⦃y : ↥(torus b ∩ torus c)⦄ ⦃v v' : ↥(torus a ∩ torus c)⦄
        (ψ : TriangleClass (torus a) (torus b) (torus c) (x : SymmetricProductSpace S d) y v)
        (φ : WhitneyClass (torus a) (torus c) (v : SymmetricProductSpace S d) v'),
        ε (x := x) (y := y) (v := v') (spliceThird ψ φ) = ε ψ * χac φ := by
  classical
  obtain ⟨hsab, hsbc, hsac⟩ := offTriple_subset (a := a) (b := b) (c := c)
  have hfree : ∀ p : ↥(offTriple a b c), (∀ i, (p : S) ∉ a i) ∧ (∀ i, (p : S) ∉ b i) ∧
      ∀ i, (p : S) ∉ c i := fun p =>
    ⟨(notMem_of_mem_offCurves (hsab p.2)).1, (notMem_of_mem_offCurves (hsab p.2)).2,
      (notMem_of_mem_offCurves (hsbc p.2)).2⟩
  -- the data of one class of third corners
  have hdata : ∀ q : Quotient (joinedSetoid a c),
      ∃ (G : (↥(offTriple a b c) → ℤ) → ℤˣ) (k : ↥(torus a ∩ torus b) → ℤˣ)
        (l : ↥(torus b ∩ torus c) → ℤˣ),
        (∀ f h, G (f + h) = G f * G h) ∧ (∀ n : ℤ, G (fun _ => n) = 1) ∧
        ∀ (x : ↥(torus a ∩ torus b)) (y : ↥(torus b ∩ torus c)) (v : ↥(torus a ∩ torus c)),
          Nonempty (TriangleClass (torus a) (torus b) (torus c)
            (x : SymmetricProductSpace S d) y v) → Quotient.mk _ v = q →
          (∀ (x' : ↥(torus a ∩ torus b))
            (φ : WhitneyClass (torus a) (torus b) (x' : SymmetricProductSpace S d) x) (F : S → ℤ),
            IsDomain a b φ F → χab φ = k x' * k x * G (fun p => F p)) ∧
          ∀ (y' : ↥(torus b ∩ torus c))
            (φ : WhitneyClass (torus b) (torus c) (y' : SymmetricProductSpace S d) y) (F : S → ℤ),
            IsDomain b c φ F → χbc φ = l y' * l y * G (fun p => F p) := by
    intro q
    obtain ⟨G, k, l, hG, hG1, h⟩ := exists_common_signs hab hbc hmeet (fun x y =>
      ∃ v : ↥(torus a ∩ torus c), Nonempty (TriangleClass (torus a) (torus b) (torus c)
        (x : SymmetricProductSpace S d) y v) ∧ Quotient.mk _ v = q)
      fun _ _ _ _ ⟨_, hψ, hv⟩ ⟨_, hψ', hv'⟩ =>
        hjoin hψ.some hψ'.some (Quotient.exact (hv.trans hv'.symm))
    exact ⟨G, k, l, hG, hG1, fun x y v hψ hv => h x y ⟨v, hψ, hv⟩⟩
  choose G k l hG hG1 hkl using hdata
  choose dac hdac using fun (v v' : ↥(torus a ∩ torus c))
    (φ : WhitneyClass (torus a) (torus c) (v : SymmetricProductSpace S d) v') => exists_isDomain φ
  choose dtri hdtri using fun (x : ↥(torus a ∩ torus b)) (y : ↥(torus b ∩ torus c))
    (v : ↥(torus a ∩ torus c))
    (ψ : TriangleClass (torus a) (torus b) (torus c) (x : SymmetricProductSpace S d) y v)
    (p : ↥(offTriple a b c)) =>
      exists_isTriangleMultiplicity (hfree p).1 (hfree p).2.1 (hfree p).2.2 ψ
  have huniq : ∀ {x : ↥(torus a ∩ torus b)} {y : ↥(torus b ∩ torus c)}
      {v : ↥(torus a ∩ torus c)}
      (ψ : TriangleClass (torus a) (torus b) (torus c) (x : SymmetricProductSpace S d) y v)
      (p : ↥(offTriple a b c)) {n : ℤ}, IsTriangleMultiplicity (p : S) ψ n →
        dtri x y v ψ p = n := fun ψ p n hn =>
    (existsUnique_isTriangleMultiplicity (hfree p).1 (hfree p).2.1 (hfree p).2.2 ψ).unique
      (hdtri _ _ _ ψ p) hn
  let cls : ↥(torus a ∩ torus c) → Quotient (joinedSetoid a c) := Quotient.mk _
  have hcls : ∀ {v v' : ↥(torus a ∩ torus c)},
      WhitneyClass (torus a) (torus c) (v : SymmetricProductSpace S d) v' → cls v = cls v' :=
    fun φ => Quotient.sound ⟨φ⟩
  refine ⟨fun v v' φ => G (cls v) (fun p => dac v v' φ p),
    fun x y v ψ => k (cls v) x * l (cls v) y * G (cls v) (dtri x y v ψ),
    fun u v w φ φ' => ?_, fun v v' φ φ' F F' n hF hF' he => ?_, fun x' x y v φ ψ => ?_,
    fun x y' y v φ ψ => ?_, fun x y v v' ψ φ => ?_⟩
  · show G _ _ = G _ _ * G _ _
    rw [← hcls φ, ← hG]
    exact congrArg _ (funext fun p => (hdac u w _).eqOn
      (isDomain_juxtapose u.2 v.2 w.2 (hdac u v φ) (hdac v w φ')) (hsac p.2))
  · show G _ _ = G _ _
    rw [show (fun p : ↥(offTriple a b c) => dac v v' φ' p) =
      (fun p : ↥(offTriple a b c) => dac v v' φ p) + fun _ => n from funext fun p => by
        rw [Pi.add_apply, (hdac v v' φ').eqOn hF' (hsac p.2), he _ (hsac p.2),
          (hdac v v' φ).eqOn hF (hsac p.2)], hG, hG1, mul_one]
  · obtain ⟨F, hF⟩ := exists_isDomain φ
    show k _ x' * l _ y * G _ _ = χab φ * (k _ x * l _ y * G _ _)
    rw [((hkl (cls v) x y v ⟨ψ⟩ rfl).1 x' φ F hF),
      show dtri x' y v (spliceFirst φ ψ) = (fun p : ↥(offTriple a b c) => F p) + dtri x y v ψ from
        funext fun p => huniq _ p (isTriangleMultiplicity_spliceFirst (hfree p).1 (hfree p).2.1
          (hfree p).2.2 ((hF _ (hsab p.2) _).2 rfl) (hdtri x y v ψ p)), hG]
    simp only [mul_assoc, mul_comm, mul_left_comm]
    rw [← mul_assoc (k (cls v) x) (k (cls v) x), Int.units_mul_self, one_mul]
  · obtain ⟨F, hF⟩ := exists_isDomain φ
    show k _ x * l _ y' * G _ _ = χbc φ * (k _ x * l _ y * G _ _)
    rw [((hkl (cls v) x y v ⟨ψ⟩ rfl).2 y' φ F hF),
      show dtri x y' v (spliceSecond φ ψ) = (fun p : ↥(offTriple a b c) => F p) + dtri x y v ψ from
        funext fun p => huniq _ p (isTriangleMultiplicity_spliceSecond (hfree p).1 (hfree p).2.1
          (hfree p).2.2 ((hF _ (hsbc p.2) _).2 rfl) (hdtri x y v ψ p)), hG]
    simp only [mul_assoc, mul_comm, mul_left_comm]
    rw [← mul_assoc (l (cls v) y) (l (cls v) y), Int.units_mul_self, one_mul]
  · show k _ x * l _ y * G _ _ = k _ x * l _ y * G _ _ * G _ _
    rw [← hcls φ, show dtri x y v' (spliceThird ψ φ) =
        dtri x y v ψ + fun p : ↥(offTriple a b c) => dac v v' φ p from
      funext fun p => huniq _ p (isTriangleMultiplicity_spliceThird (hfree p).1 (hfree p).2.1
        (hfree p).2.2 (hdtri x y v ψ p) ((hdac v v' φ _ (hsac p.2) _).2 rfl)), hG, ← mul_assoc]

variable {χac : ∀ ⦃v v' : ↥(torus a ∩ torus c)⦄,
    WhitneyClass (torus a) (torus c) (v : SymmetricProductSpace S d) v' → ℤˣ}

/-- **The signs of the first pair and of triangles**, from those of the other two pairs when the
first corner of a triangle determines the other two up to joining. -/
theorem exists_triangle_characters_converse
    (hac : ∀ ⦃u v w : ↥(torus a ∩ torus c)⦄
      (φ : WhitneyClass (torus a) (torus c) (u : SymmetricProductSpace S d) v)
      (φ' : WhitneyClass (torus a) (torus c) (v : SymmetricProductSpace S d) w),
      χac (v := u) (v' := w) (juxtapose φ φ') = χac φ * χac φ')
    (hbc : ∀ ⦃x y z : ↥(torus b ∩ torus c)⦄
      (φ : WhitneyClass (torus b) (torus c) (x : SymmetricProductSpace S d) y)
      (φ' : WhitneyClass (torus b) (torus c) (y : SymmetricProductSpace S d) z),
      χbc (x := x) (y := z) (juxtapose φ φ') = χbc φ * χbc φ')
    (hmeet : ∀ (v : ↥(torus a ∩ torus c)) (y : ↥(torus b ∩ torus c))
      (φ : WhitneyClass (torus a) (torus c) (v : SymmetricProductSpace S d) v)
      (φ' : WhitneyClass (torus b) (torus c) (y : SymmetricProductSpace S d) y)
      (F F' : S → ℤ) (k : ℤ), IsDomain a c φ F → IsDomain b c φ' F' →
      (∀ p ∈ offTriple a b c, (2 : ℤ) ∣ F p - F' p - k) →
      χac (v := v) (v' := v) φ = χbc (x := y) (y := y) φ')
    (hjoin : ∀ ⦃x x' : ↥(torus a ∩ torus b)⦄ ⦃y y' : ↥(torus b ∩ torus c)⦄
      ⦃v v' : ↥(torus a ∩ torus c)⦄,
      TriangleClass (torus a) (torus b) (torus c) (x : SymmetricProductSpace S d) y v →
      TriangleClass (torus a) (torus b) (torus c) (x' : SymmetricProductSpace S d) y' v' →
      Nonempty (WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) x') →
        Nonempty (WhitneyClass (torus a) (torus c) (v : SymmetricProductSpace S d) v') ∧
          Nonempty (WhitneyClass (torus b) (torus c) (y : SymmetricProductSpace S d) y')) :
    ∃ (χab : ∀ ⦃x x' : ↥(torus a ∩ torus b)⦄,
        WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) x' → ℤˣ)
      (ε : ∀ ⦃x : ↥(torus a ∩ torus b)⦄ ⦃y : ↥(torus b ∩ torus c)⦄ ⦃v : ↥(torus a ∩ torus c)⦄,
        TriangleClass (torus a) (torus b) (torus c) (x : SymmetricProductSpace S d) y v → ℤˣ),
      (∀ ⦃u v w : ↥(torus a ∩ torus b)⦄
        (φ : WhitneyClass (torus a) (torus b) (u : SymmetricProductSpace S d) v)
        (φ' : WhitneyClass (torus a) (torus b) (v : SymmetricProductSpace S d) w),
        χab (x := u) (x' := w) (juxtapose φ φ') = χab φ * χab φ') ∧
      (∀ ⦃x x' : ↥(torus a ∩ torus b)⦄
        (φ φ' : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) x')
        (F F' : S → ℤ) (k : ℤ), IsDomain a b φ F → IsDomain a b φ' F' →
        (∀ p ∈ offCurves a b, F' p = F p + k) → χab φ' = χab φ) ∧
      (∀ ⦃x' x : ↥(torus a ∩ torus b)⦄ ⦃y : ↥(torus b ∩ torus c)⦄ ⦃v : ↥(torus a ∩ torus c)⦄
        (φ : WhitneyClass (torus a) (torus b) (x' : SymmetricProductSpace S d) x)
        (ψ : TriangleClass (torus a) (torus b) (torus c) (x : SymmetricProductSpace S d) y v),
        ε (x := x') (y := y) (v := v) (spliceFirst φ ψ) = χab φ * ε ψ) ∧
      (∀ ⦃x : ↥(torus a ∩ torus b)⦄ ⦃y' y : ↥(torus b ∩ torus c)⦄ ⦃v : ↥(torus a ∩ torus c)⦄
        (φ : WhitneyClass (torus b) (torus c) (y' : SymmetricProductSpace S d) y)
        (ψ : TriangleClass (torus a) (torus b) (torus c) (x : SymmetricProductSpace S d) y v),
        ε (x := x) (y := y') (v := v) (spliceSecond φ ψ) = χbc φ * ε ψ) ∧
      ∀ ⦃x : ↥(torus a ∩ torus b)⦄ ⦃y : ↥(torus b ∩ torus c)⦄ ⦃v v' : ↥(torus a ∩ torus c)⦄
        (ψ : TriangleClass (torus a) (torus b) (torus c) (x : SymmetricProductSpace S d) y v)
        (φ : WhitneyClass (torus a) (torus c) (v : SymmetricProductSpace S d) v'),
        ε (x := x) (y := y) (v := v') (spliceThird ψ φ) = ε ψ * χac φ := by
  classical
  obtain ⟨hsab, hsbc, hsac⟩ := offTriple_subset (a := a) (b := b) (c := c)
  have hfree : ∀ p : ↥(offTriple a b c), (∀ i, (p : S) ∉ a i) ∧ (∀ i, (p : S) ∉ b i) ∧
      ∀ i, (p : S) ∉ c i := fun p =>
    ⟨(notMem_of_mem_offCurves (hsab p.2)).1, (notMem_of_mem_offCurves (hsab p.2)).2,
      (notMem_of_mem_offCurves (hsbc p.2)).2⟩
  -- the data of one class of first corners
  choose G k l hG hG1 hkl using fun q : Quotient (joinedSetoid a b) =>
    exists_common_signs hac hbc hmeet (fun v y =>
      ∃ x : ↥(torus a ∩ torus b), Nonempty (TriangleClass (torus a) (torus b) (torus c)
        (x : SymmetricProductSpace S d) y v) ∧ Quotient.mk _ x = q)
      fun _ _ _ _ ⟨_, hψ, hx⟩ ⟨_, hψ', hx'⟩ =>
        hjoin hψ.some hψ'.some (Quotient.exact (hx.trans hx'.symm))
  choose dab hdab using fun (x x' : ↥(torus a ∩ torus b))
    (φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) x') => exists_isDomain φ
  choose dtri hdtri using fun (x : ↥(torus a ∩ torus b)) (y : ↥(torus b ∩ torus c))
    (v : ↥(torus a ∩ torus c))
    (ψ : TriangleClass (torus a) (torus b) (torus c) (x : SymmetricProductSpace S d) y v)
    (p : ↥(offTriple a b c)) =>
      exists_isTriangleMultiplicity (hfree p).1 (hfree p).2.1 (hfree p).2.2 ψ
  have huniq : ∀ {x : ↥(torus a ∩ torus b)} {y : ↥(torus b ∩ torus c)}
      {v : ↥(torus a ∩ torus c)}
      (ψ : TriangleClass (torus a) (torus b) (torus c) (x : SymmetricProductSpace S d) y v)
      (p : ↥(offTriple a b c)) {n : ℤ}, IsTriangleMultiplicity (p : S) ψ n →
        dtri x y v ψ p = n := fun ψ p n hn =>
    (existsUnique_isTriangleMultiplicity (hfree p).1 (hfree p).2.1 (hfree p).2.2 ψ).unique
      (hdtri _ _ _ ψ p) hn
  let cls : ↥(torus a ∩ torus b) → Quotient (joinedSetoid a b) := Quotient.mk _
  have hcls : ∀ {x x' : ↥(torus a ∩ torus b)},
      WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) x' → cls x = cls x' :=
    fun φ => Quotient.sound ⟨φ⟩
  refine ⟨fun x x' φ => G (cls x) (fun p => dab x x' φ p),
    fun x y v ψ => k (cls x) v * l (cls x) y * G (cls x) (dtri x y v ψ),
    fun u v w φ φ' => ?_, fun x x' φ φ' F F' n hF hF' he => ?_, fun x' x y v φ ψ => ?_,
    fun x y' y v φ ψ => ?_, fun x y v v' ψ φ => ?_⟩
  · show G _ _ = G _ _ * G _ _
    rw [← hcls φ, ← hG]
    exact congrArg _ (funext fun p => (hdab u w _).eqOn
      (isDomain_juxtapose u.2 v.2 w.2 (hdab u v φ) (hdab v w φ')) (hsab p.2))
  · show G _ _ = G _ _
    rw [show (fun p : ↥(offTriple a b c) => dab x x' φ' p) =
      (fun p : ↥(offTriple a b c) => dab x x' φ p) + fun _ => n from funext fun p => by
        rw [Pi.add_apply, (hdab x x' φ').eqOn hF' (hsab p.2), he _ (hsab p.2),
          (hdab x x' φ).eqOn hF (hsab p.2)], hG, hG1, mul_one]
  · show k _ v * l _ y * G _ _ = G _ _ * (k _ v * l _ y * G _ _)
    rw [show dtri x' y v (spliceFirst φ ψ) =
        (fun p : ↥(offTriple a b c) => dab x' x φ p) + dtri x y v ψ from
      funext fun p => huniq _ p (isTriangleMultiplicity_spliceFirst (hfree p).1 (hfree p).2.1
        (hfree p).2.2 ((hdab x' x φ _ (hsab p.2) _).2 rfl) (hdtri x y v ψ p)), hG, hcls φ]
    ac_rfl
  · obtain ⟨F, hF⟩ := exists_isDomain φ
    show k _ v * l _ y' * G _ _ = χbc φ * (k _ v * l _ y * G _ _)
    rw [(hkl (cls x) v y ⟨x, ⟨ψ⟩, rfl⟩).2 y' φ F hF,
      show dtri x y' v (spliceSecond φ ψ) = (fun p : ↥(offTriple a b c) => F p) + dtri x y v ψ from
        funext fun p => huniq _ p (isTriangleMultiplicity_spliceSecond (hfree p).1 (hfree p).2.1
          (hfree p).2.2 ((hF _ (hsbc p.2) _).2 rfl) (hdtri x y v ψ p)), hG]
    simp only [mul_assoc, mul_comm, mul_left_comm]
    rw [← mul_assoc (l (cls x) y) (l (cls x) y), Int.units_mul_self, one_mul]
  · obtain ⟨F, hF⟩ := exists_isDomain φ
    show k _ v' * l _ y * G _ _ = k _ v * l _ y * G _ _ * χac φ
    rw [(hkl (cls x) v' y ⟨x, ⟨spliceThird ψ φ⟩, rfl⟩).1 v φ F hF,
      show dtri x y v' (spliceThird ψ φ) =
        dtri x y v ψ + fun p : ↥(offTriple a b c) => F p from
      funext fun p => huniq _ p (isTriangleMultiplicity_spliceThird (hfree p).1 (hfree p).2.1
        (hfree p).2.2 (hdtri x y v ψ p) ((hF _ (hsac p.2) _).2 rfl)), hG]
    simp only [mul_assoc, mul_comm, mul_left_comm]
    rw [← mul_assoc (k (cls x) v) (k (cls x) v), Int.units_mul_self, one_mul]

end FarFloer.Signs
