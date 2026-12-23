/-
Lemmas only: signs of classes as signs of domains in every diagram.
-/
import Canon.Lemmas.FloerApplications.Based.Stab.DomainSigns
import Canon.Lemmas.FloerApplications.Based.Stab.Proofs.CircleLoops

/-!
# Signs of classes are signs of domains

With two circles in each family every function with the corners of two generators is the domain of
a class.  With one circle in each family this fails, but then the non-zero domains of loops off
the basepoints belong to generators all of which are joined off them, and an even one has its half
among them.  So one character of the functions on the regions extends the sign on these loops,
and in every diagram signs of classes off the basepoints are signs of domains.

## Main results

* `FarFloer.Based.hasDomainSigns`: signs of classes are signs of domains.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open Set Filter Topology HeegaardFloer HeegaardFloer.WhitneyPath HeegaardFloer.CurveFamily
open FloerAnalysis SymmetricProductSpace
open FarFloer.Based.OneCircle (HasAvoidingRep)

noncomputable section

namespace FarFloer.Based

namespace IsDomainBetween

variable {B : BasedDiagram} {x y : B.Generator} {F : B.Surface → ℤ}

/-- Half of twice a function between a generator and itself. -/
theorem half (h : IsDomainBetween B x x (F + F)) : IsDomainBetween B x x F := by
  refine ⟨fun p hp q hq => ?_, fun p hp => ?_⟩
  · have := h.eq_on_regions p hp q hq
    simp only [Pi.add_apply] at this
    omega
  · obtain ⟨Ψ, hΨ, hax, hK⟩ := h.hasCorners p hp
    refine ⟨Ψ, hΨ, hax, ?_⟩
    simp only [CornerChart.alternatingSum, Pi.add_apply] at hK ⊢
    omega

end IsDomainBetween

namespace OneCircle

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {a b : Fin 1 → Circle → S} {x y : SymmetricProductSpace S 1} {f : S → ℤ}

/-- A function with the corners of two generators has a boundary. -/
theorem exists_isBoundary (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (hy : y ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (hf : ∀ z ∈ offCurves (range ∘ a) (range ∘ b),
      ∀ w ∈ connectedComponentIn (offCurves (range ∘ a) (range ∘ b)) z, f w = f z)
    (hK : DomainBoundary.HasCorners (⋃ k, range (a k)) (⋃ k, range (b k)) f x y) :
    ∃ s t s' t', IsBoundary a b x y f s t s' t' := by
  obtain ⟨s, t, s', t', hs, ht, hs', ht', hja, hjb⟩ :=
    DomainBoundary.exists_boundary ha hb hab hf hK hx hy
  have he : ∀ (c : Fin 1 → Circle → S) (v : Fin 1 → ℝ),
      (fun k => c k (Circle.exp (v 0))) = fun k => c k (Circle.exp (v k)) :=
    fun c v => funext fun k => by rw [Subsingleton.elim k 0]
  refine ⟨s 0, t 0, s' 0, t' 0, ⟨he a s ▸ hs, he a t ▸ ht, he b s' ▸ hs', he b t' ▸ ht',
    fun k θ h => ?_, fun k θ h => ?_⟩⟩
  · obtain rfl := Subsingleton.elim k 0
    exact hja 0 θ fun hh => (mem_iUnion.1 hh).elim h
  · obtain rfl := Subsingleton.elim k 0
    exact hjb 0 θ fun hh => (mem_iUnion.1 hh).elim h

end OneCircle

section One

variable {B : BasedDiagram} (hd : B.d = 1) {x y : B.Generator}

include hd in
/-- Halves of even domains of loops off the basepoints are domains of such loops. -/
theorem exists_avoiding_half_one (m₀ : Fin B.k) {φ : WhitneyClass (torus (range ∘ B.lower))
      (torus (range ∘ B.upper)) (x : SymmetricProductSpace B.Surface B.d) x}
    (hφ : HasAvoidingRep (range B.w) φ) {g : B.Surface → ℤ}
    (hφg : IsDomain (range ∘ B.lower) (range ∘ B.upper) φ (g + g))
    (hg : IsDomainBetween B x x g) (hgo : g (B.w m₀) = 0) :
    ∃ ψ : WhitneyClass (torus (range ∘ B.lower)) (torus (range ∘ B.upper))
        (x : SymmetricProductSpace B.Surface B.d) x,
      HasAvoidingRep (range B.w) ψ ∧ IsDomain (range ∘ B.lower) (range ∘ B.upper) ψ g := by
  classical
  have key : ∀ {d : ℕ} {a b : Fin d → Circle → B.Surface}, d = 1 → IsCurveFamily a →
      IsCurveFamily b → Crosses a b → ∀ {P : Finset B.Surface},
      (P : Set B.Surface) ⊆ offCurves (range ∘ a) (range ∘ b) → ∀ {o : B.Surface}, o ∈ P →
      ∀ {x : SymmetricProductSpace B.Surface d}, x ∈ torus (range ∘ a) ∩ torus (range ∘ b) →
      ∀ {φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x},
      HasAvoidingRep (P : Set B.Surface) φ →
      IsDomain (range ∘ a) (range ∘ b) φ (g + g) →
      (∀ z ∈ offCurves (range ∘ a) (range ∘ b),
        ∀ w ∈ connectedComponentIn (offCurves (range ∘ a) (range ∘ b)) z, g w = g z) →
      DomainBoundary.HasCorners (⋃ k, range (a k)) (⋃ k, range (b k)) g x x → g o = 0 →
      ∃ ψ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x,
        HasAvoidingRep (P : Set B.Surface) ψ ∧ IsDomain (range ∘ a) (range ∘ b) ψ g := by
    intro d a b hd1 ha hb hab P hP o hoP x hx φ hφ hφg hr hK hgo
    subst hd1
    have : Nonempty ↥((P : Set B.Surface)ᶜ) :=
      ⟨⟨a 0 1, (OneCircle.notMem_of_subset_offCurves hP).1 1⟩⟩
    have := OneCircle.pathConnectedSpace_compl P
    obtain ⟨s, t, s', t', h⟩ := OneCircle.exists_isBoundary ha hb hab hx hx hr hK
    exact OneCircle.exists_avoiding_half ha hb hab hP hφ hφg h hoP hgo fun p hp =>
      DomainBoundary.eventually_eq_of_regions (DomainBoundary.isClosed_curves ha)
        (DomainBoundary.isClosed_curves hb) hr hp
  have hcoe : ((Finset.univ.image B.w : Finset B.Surface) : Set B.Surface) = range B.w := by simp
  rw [← hcoe] at hφ ⊢
  exact key hd B.isCurveFamily_lower B.isCurveFamily_upper B.crosses
    (hcoe.subset.trans (range_subset_iff.2 fun m => B.w_notMem m))
    (Finset.mem_image_of_mem B.w (Finset.mem_univ m₀)) x.2 hφ hφg hg.eq_on_regions hg.hasCorners hgo

include hd in
/-- Two generators with loops off the basepoints whose domains do not vanish are joined off
them. -/
theorem exists_avoiding_join_one {φ : WhitneyClass (torus (range ∘ B.lower))
      (torus (range ∘ B.upper)) (x : SymmetricProductSpace B.Surface B.d) x} {fx : B.Surface → ℤ}
    (hφ : HasAvoidingRep (range B.w) φ)
    (hfx : IsDomain (range ∘ B.lower) (range ∘ B.upper) φ fx)
    (hnx : ∃ q ∈ offCurves (range ∘ B.lower) (range ∘ B.upper), fx q ≠ 0)
    {ψ : WhitneyClass (torus (range ∘ B.lower))
      (torus (range ∘ B.upper)) (y : SymmetricProductSpace B.Surface B.d) y} {fy : B.Surface → ℤ}
    (hψ : HasAvoidingRep (range B.w) ψ)
    (hfy : IsDomain (range ∘ B.lower) (range ∘ B.upper) ψ fy)
    (hny : ∃ q ∈ offCurves (range ∘ B.lower) (range ∘ B.upper), fy q ≠ 0) :
    ∃ η : WhitneyClass (torus (range ∘ B.lower)) (torus (range ∘ B.upper))
        (x : SymmetricProductSpace B.Surface B.d) y, HasAvoidingRep (range B.w) η := by
  classical
  have key : ∀ {d : ℕ} {a b : Fin d → Circle → B.Surface}, d = 1 → ∀ (_ : IsCurveFamily a)
      (_ : IsCurveFamily b), Crosses a b → ∀ {P : Finset B.Surface},
      (P : Set B.Surface) ⊆ offCurves (range ∘ a) (range ∘ b) → ∀ {o : B.Surface}, o ∈ P →
      (∀ q ∉ ⋃ i, range (a i), ∃ w ∈ (P : Set B.Surface),
        w ∈ connectedComponentIn (⋃ i, range (a i))ᶜ q) →
      (∀ q ∉ ⋃ i, range (b i), ∃ w ∈ (P : Set B.Surface),
        w ∈ connectedComponentIn (⋃ i, range (b i))ᶜ q) →
      ∀ {x y : SymmetricProductSpace B.Surface d}, x ∈ torus (range ∘ a) ∩ torus (range ∘ b) →
      y ∈ torus (range ∘ a) ∩ torus (range ∘ b) →
      ∀ {φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x} {fx : B.Surface → ℤ},
      HasAvoidingRep (P : Set B.Surface) φ → IsDomain (range ∘ a) (range ∘ b) φ fx →
      (∃ q ∈ offCurves (range ∘ a) (range ∘ b), fx q ≠ 0) →
      ∀ {ψ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) y y} {fy : B.Surface → ℤ},
      HasAvoidingRep (P : Set B.Surface) ψ → IsDomain (range ∘ a) (range ∘ b) ψ fy →
      (∃ q ∈ offCurves (range ∘ a) (range ∘ b), fy q ≠ 0) →
      ∃ η : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y,
        HasAvoidingRep (P : Set B.Surface) η := by
    intro d a b hd1 ha hb hab P hP o hoP hja hjb x y hx hy φ fx hφ hfx hnx ψ fy hψ hfy hny
    subst hd1
    have : Nonempty ↥((P : Set B.Surface)ᶜ) :=
      ⟨⟨a 0 1, (OneCircle.notMem_of_subset_offCurves hP).1 1⟩⟩
    have := OneCircle.pathConnectedSpace_compl P
    have hU : ∀ c : Fin 1 → Circle → B.Surface, ⋃ i, range (c i) = range (c 0) :=
      fun c => ciSup_unique
    rw [hU] at hja hjb
    exact OneCircle.exists_avoiding_of_loops ha hb hab hP hoP hja hjb hx hy hφ hfx hnx hψ hfy hny
  obtain ⟨q, hq, hq'⟩ := hnx
  obtain ⟨m₀, -⟩ := (B.lower_component q fun h => hq (Or.inl h)).exists
  have hcoe : ((Finset.univ.image B.w : Finset B.Surface) : Set B.Surface) = range B.w := by simp
  rw [← hcoe] at hφ hψ ⊢
  exact key hd B.isCurveFamily_lower B.isCurveFamily_upper B.crosses
    (hcoe.subset.trans (range_subset_iff.2 fun m => B.w_notMem m))
    (Finset.mem_image_of_mem B.w (Finset.mem_univ m₀))
    (fun p hp => let ⟨m, hm⟩ := (B.lower_component p hp).exists
      ⟨B.w m, hcoe.superset (mem_range_self m), hm⟩)
    (fun p hp => let ⟨m, hm⟩ := (B.upper_component p hp).exists
      ⟨B.w m, hcoe.superset (mem_range_self m), hm⟩)
    x.2 y.2 hφ hfx ⟨q, hq, hq'⟩ hψ hfy hny

end One

section Signs

variable {B : BasedDiagram} {χ : ∀ ⦃x y : B.Generator⦄, WhitneyClass (torus (range ∘ B.lower))
  (torus (range ∘ B.upper)) (x : SymmetricProductSpace B.Surface B.d) y → ℤˣ}

/-- A basepoint is none of the points of a generator. -/
theorem w_notMem_points (m : Fin B.k) (x : B.Generator) : B.w m ∉ points x.1 := by
  obtain ⟨p, hp, hpx⟩ := x.2.1
  intro h
  rw [← hpx] at h
  obtain ⟨k, hk⟩ := mem_points_mk.1 h
  exact (B.w_notMem_circle m k).1 (hk ▸ hp k)

/-- Classes with equal domains off the circles have equal signs. -/
theorem IsClassSign.eq_of_eqOn (h : IsClassSign B χ) {x y : B.Generator}
    {φ φ' : WhitneyClass (torus (range ∘ B.lower)) (torus (range ∘ B.upper))
      (x : SymmetricProductSpace B.Surface B.d) y} {F F' : B.Surface → ℤ}
    (hF : IsDomain (range ∘ B.lower) (range ∘ B.upper) φ F)
    (hF' : IsDomain (range ∘ B.lower) (range ∘ B.upper) φ' F')
    (he : EqOn F' F (offCurves (range ∘ B.lower) (range ∘ B.upper))) : χ φ' = χ φ :=
  h.eq_of_add_const 0 hF hF' fun p hp => by rw [he hp, add_zero]

/-- A sign of a loop off the basepoints whose domain is congruent to a constant modulo two is
one. -/
theorem IsClassSign.eq_one_of_even (h : IsClassSign B χ) (hd : B.d = 1) (m₀ : Fin B.k)
    {x : B.Generator} {φ : WhitneyClass (torus (range ∘ B.lower)) (torus (range ∘ B.upper))
      (x : SymmetricProductSpace B.Surface B.d) x}
    (hφ : HasAvoidingRep (range B.w) φ) {F : B.Surface → ℤ}
    (hF : IsDomain (range ∘ B.lower) (range ∘ B.upper) φ F) {k : ℤ}
    (hk : ∀ p ∈ offCurves (range ∘ B.lower) (range ∘ B.upper), (2 : ℤ) ∣ F p - k) :
    χ (x := x) (y := x) φ = 1 := by
  classical
  have ho : B.w m₀ ∈ offCurves (range ∘ B.lower) (range ∘ B.upper) := B.w_notMem m₀
  have hzero : F (B.w m₀) = 0 := hφ.domain_eq_zero hF (mem_range_self m₀) ho
  have heven : ∀ p ∈ offCurves (range ∘ B.lower) (range ∘ B.upper), (2 : ℤ) ∣ F p := fun p hp => by
    have := dvd_sub (hk p hp) (hk _ ho)
    simpa [hzero] using this
  set g : B.Surface → ℤ := fun p =>
    if p ∈ offCurves (range ∘ B.lower) (range ∘ B.upper) then F p / 2 else 0
  have hgg : IsDomain (range ∘ B.lower) (range ∘ B.upper) φ (g + g) :=
    IsDomain.congr hF fun p hp => by
      have := heven p hp
      simp only [g, Pi.add_apply, if_pos hp]
      omega
  have hg : g (B.w m₀) = 0 := by simp [g, hzero]
  obtain ⟨ψ, -, hψ⟩ := exists_avoiding_half_one hd m₀ hφ hgg
    (isDomainBetween_of_isDomain hgg).half hg
  rw [h.eq_of_eqOn (isDomain_juxtapose x.2 x.2 x.2 hψ hψ) hgg fun _ _ => rfl, h.mul,
    Int.units_mul_self]

/-- A sign and its inverse class. -/
theorem IsClassSign.inverse_mul (h : IsClassSign B χ) {x y : B.Generator}
    {φ : WhitneyClass (torus (range ∘ B.lower)) (torus (range ∘ B.upper))
      (x : SymmetricProductSpace B.Surface B.d) y}
    {ψ : WhitneyClass (torus (range ∘ B.lower)) (torus (range ∘ B.upper))
      (y : SymmetricProductSpace B.Surface B.d) x}
    (he : juxtapose φ ψ = (classEquiv x.2 x.2).symm (Path.Homotopic.Quotient.refl _)) :
    χ ψ = χ φ := by
  have h1 : χ φ * χ ψ = 1 := by
    rw [← h.mul, he]
    exact Signs.character_refl h.mul x
  calc χ ψ = χ φ * (χ φ * χ ψ) := by rw [← mul_assoc, Int.units_mul_self, one_mul]
    _ = χ φ := by rw [h1, mul_one]

/-- Generators joined off the basepoints, as a setoid. -/
def avoidingSetoid (B : BasedDiagram) : Setoid B.Generator where
  r x y := ∃ φ : WhitneyClass (torus (range ∘ B.lower)) (torus (range ∘ B.upper))
    (x : SymmetricProductSpace B.Surface B.d) y, HasAvoidingRep (range B.w) φ
  iseqv := ⟨fun x => ⟨_, OneCircle.hasAvoidingRep_refl x.2
      (forall_mem_range.2 fun m => w_notMem_points m x)⟩,
    fun {x y} ⟨_, h⟩ => let ⟨ψ, hψ, _⟩ := h.exists_inverse x.2 y.2; ⟨ψ, hψ⟩,
    fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.juxtapose h'⟩⟩

/-- **One character** reads the signs of all loops off the basepoints. -/
theorem IsClassSign.exists_loop_character (h : IsClassSign B χ) (hd : B.d = 1) :
    ∃ G : (↥(offCurves (range ∘ B.lower) (range ∘ B.upper)) → ℤ) → ℤˣ,
      (∀ f g, G (f + g) = G f * G g) ∧ (∀ k : ℤ, G (fun _ => k) = 1) ∧
      ∀ (x : B.Generator) (φ : WhitneyClass (torus (range ∘ B.lower)) (torus (range ∘ B.upper))
          (x : SymmetricProductSpace B.Surface B.d) x) (F : B.Surface → ℤ),
          HasAvoidingRep (range B.w) φ → IsDomain (range ∘ B.lower) (range ∘ B.upper) φ F →
          χ (x := x) (y := x) φ = G fun p => F p := by
  classical
  set W := offCurves (range ∘ B.lower) (range ∘ B.upper)
  have hvanish : ∀ (x : B.Generator) (φ : WhitneyClass (torus (range ∘ B.lower))
      (torus (range ∘ B.upper)) (x : SymmetricProductSpace B.Surface B.d) x) (F : B.Surface → ℤ),
      IsDomain (range ∘ B.lower) (range ∘ B.upper) φ F → (∀ p ∈ W, F p = 0) →
      χ (x := x) (y := x) φ = 1 := fun x φ F hF h0 => h.eq_one_of_const x φ F 0 hF h0
  by_cases hq : ∃ (x₀ : B.Generator) (φ : WhitneyClass (torus (range ∘ B.lower))
      (torus (range ∘ B.upper)) (x₀ : SymmetricProductSpace B.Surface B.d) x₀)
      (F : B.Surface → ℤ), HasAvoidingRep (range B.w) φ ∧
      IsDomain (range ∘ B.lower) (range ∘ B.upper) φ F ∧ ∃ p ∈ W, F p ≠ 0
  swap
  · push Not at hq
    exact ⟨fun _ => 1, fun _ _ => (one_mul 1).symm, fun _ => rfl,
      fun x φ F hφ hF => hvanish x φ F hF (hq x φ F hφ hF)⟩
  obtain ⟨x₀, φ₀, F₀, hφ₀, hF₀, hne₀⟩ := hq
  obtain ⟨m₀, -⟩ := (B.lower_component _ fun hl => hne₀.choose_spec.1 (Or.inl hl)).exists
  let A : AddSubgroup (↥W → ℤ) :=
    { carrier := {f | ∃ (φ : WhitneyClass (torus (range ∘ B.lower)) (torus (range ∘ B.upper))
          (x₀ : SymmetricProductSpace B.Surface B.d) x₀) (F : B.Surface → ℤ),
        HasAvoidingRep (range B.w) φ ∧ IsDomain (range ∘ B.lower) (range ∘ B.upper) φ F ∧
          (fun p : ↥W => F p) = f}
      add_mem' := by
        rintro _ _ ⟨φ, F, hφ, hF, rfl⟩ ⟨φ', F', hφ', hF', rfl⟩
        exact ⟨_, F + F', hφ.juxtapose hφ', isDomain_juxtapose x₀.2 x₀.2 x₀.2 hF hF', rfl⟩
      zero_mem' := ⟨_, 0, OneCircle.hasAvoidingRep_refl x₀.2
          (forall_mem_range.2 fun m => w_notMem_points m x₀),
        Signs.isDomain_refl x₀.2, rfl⟩
      neg_mem' := by
        rintro _ ⟨φ, F, hφ, hF, rfl⟩
        obtain ⟨ψ, hψ, -, hψF⟩ := hφ.exists_inverse x₀.2 x₀.2
        exact ⟨ψ, -F, hψ, hψF F hF, rfl⟩ }
  choose φA FA hφA hFA heA using fun f : A => f.2
  have hsame : ∀ (f : A) (φ : WhitneyClass (torus (range ∘ B.lower)) (torus (range ∘ B.upper))
      (x₀ : SymmetricProductSpace B.Surface B.d) x₀) (F : B.Surface → ℤ),
      IsDomain (range ∘ B.lower) (range ∘ B.upper) φ F → (fun p : ↥W => F p) = f →
      χ (x := x₀) (y := x₀) φ = χ (x := x₀) (y := x₀) (φA f) := fun f φ F hF he =>
    h.eq_of_eqOn (hFA f) hF fun p hp => congrFun (he.trans (heA f).symm) ⟨p, hp⟩
  obtain ⟨G, hG, hG1, hGA, -⟩ := Signs.exists_common_extension A
    (⊥ : AddSubgroup (↥W → ℤ)) (fun f => χ (x := x₀) (y := x₀) (φA f)) (fun _ => 1)
    (fun f g => by
      refine (hsame (f + g) _ _ (isDomain_juxtapose x₀.2 x₀.2 x₀.2 (hFA f) (hFA g)) ?_).symm.trans
        (h.mul _ _)
      show (fun p : ↥W => FA f p) + (fun p : ↥W => FA g p) = _
      rw [heA f, heA g, AddSubgroup.coe_add])
    (fun _ _ => (one_mul 1).symm) fun f g k hdvd => by
      refine h.eq_one_of_even hd m₀ (hφA f) (hFA f) (k := k) fun p hp => ?_
      have := hdvd ⟨p, hp⟩
      rwa [AddSubgroup.mem_bot.1 g.2, ← heA f, Pi.zero_apply, sub_zero] at this
  refine ⟨G, hG, hG1, fun x φ F hφ hF => ?_⟩
  by_cases hne : ∃ p ∈ W, F p ≠ 0
  swap
  · push Not at hne
    rw [hvanish x φ F hF hne, show (fun p : ↥W => F p) = fun _ => 0 from
      funext fun p => hne p p.2, hG1 0]
  obtain ⟨η, hη⟩ := exists_avoiding_join_one hd hφ₀ hF₀ hne₀ hφ hF hne
  obtain ⟨F₁, hηF⟩ := exists_isDomain η
  obtain ⟨η', hη', he, hη'F⟩ := hη.exists_inverse x₀.2 x.2
  have hdom := isDomain_juxtapose x₀.2 x.2 x₀.2
    (isDomain_juxtapose x₀.2 x.2 x.2 hηF hF) (hη'F _ hηF)
  have hL : (fun p : ↥W => F p) ∈ A :=
    ⟨_, _, (hη.juxtapose hφ).juxtapose hη', hdom, funext fun p => by simp⟩
  rw [show G (fun p : ↥W => F p) = _ from hGA ⟨_, hL⟩,
    ← hsame ⟨_, hL⟩ _ _ hdom (funext fun p => by simp), h.mul, h.mul, h.inverse_mul he,
    mul_comm (χ η) (χ (x := x) (y := x) φ), mul_assoc, Int.units_mul_self, mul_one]

/-- **Signs of classes are signs of domains.** -/
theorem hasDomainSigns (B : BasedDiagram) : HasDomainSigns B := by
  rcases le_or_gt 2 B.d with hd | hd
  · exact hasDomainSigns_of_two_le hd
  replace hd : B.d = 1 := by have := B.d_pos; omega
  intro χ h
  classical
  set W := offCurves (range ∘ B.lower) (range ∘ B.upper)
  obtain ⟨G, hG, hG1, hGread⟩ := h.exists_loop_character hd
  let rep : B.Generator → B.Generator := fun x => (Quotient.mk (avoidingSetoid B) x).out
  have hrep : ∀ x, ∃ η : WhitneyClass (torus (range ∘ B.lower)) (torus (range ∘ B.upper))
      (rep x : SymmetricProductSpace B.Surface B.d) x, HasAvoidingRep (range B.w) η := fun x =>
    Quotient.exact (Quotient.out_eq (Quotient.mk (avoidingSetoid B) x))
  choose η hη using hrep
  choose dom hdom using fun x => exists_isDomain (η x)
  have hneg : ∀ f : ↥W → ℤ, G (-f) = G f := fun f => by
    have e := hG (-f) f
    rw [neg_add_cancel, show (0 : ↥W → ℤ) = fun _ => (0 : ℤ) from rfl, hG1] at e
    rw [← mul_right_inj (G (-f)), Int.units_mul_self, e]
  let k : B.Generator → ℤˣ := fun x =>
    χ (x := rep x) (y := x) (η x) * G fun p => dom x p
  refine ⟨fun x y F => k x * k y * G fun p => F p,
    ⟨fun {x y z F F'} hF hF' => ?_, fun {x y F F'} n hF hF' hn => ?_⟩,
    fun x y u hu F hF havoid => ?_⟩
  · show _ = _ * (k y * k z * G fun p => F' p)
    rw [show (fun p : ↥W => (F + F') p) = (fun p : ↥W => F p) + fun p : ↥W => F' p from rfl, hG]
    calc k x * k z * ((G fun p => F p) * G fun p => F' p)
        = k x * (k y * k y) * k z * ((G fun p => F p) * G fun p => F' p) := by
          rw [Int.units_mul_self, mul_one]
      _ = _ := by ac_rfl
  · show _ * G _ = _ * G _
    rw [show (fun p : ↥W => F' p) = (fun p : ↥W => F p) + fun _ => n from
      funext fun p => hn p p.2, hG, hG1, mul_one]
  have hφ : HasAvoidingRep (range B.w) (Quot.mk _ ⟨u, hu⟩ : WhitneyClass
      (torus (range ∘ B.lower)) (torus (range ∘ B.upper))
      (x : SymmetricProductSpace B.Surface B.d) y) :=
    ⟨⟨u, hu⟩, rfl, fun z => forall_mem_range.2 (havoid z)⟩
  have hr : rep x = rep y := congrArg Quotient.out (Quotient.sound (s := avoidingSetoid B)
    ⟨_, hφ⟩)
  set φ : WhitneyClass (torus (range ∘ B.lower)) (torus (range ∘ B.upper))
    (x : SymmetricProductSpace B.Surface B.d) y := Quot.mk _ ⟨u, hu⟩
  have key : ∀ (r : B.Generator) (_ : rep y = r) (α : WhitneyClass (torus (range ∘ B.lower))
      (torus (range ∘ B.upper)) (r : SymmetricProductSpace B.Surface B.d) y) (D : B.Surface → ℤ),
      HasAvoidingRep (range B.w) α → IsDomain (range ∘ B.lower) (range ∘ B.upper) α D →
      χ (x := r) (y := y) α * G (fun p => D p) = k y := by
    rintro _ rfl α D hα hD
    obtain ⟨β, hβ, he, hβD⟩ := (hη y).exists_inverse (rep y).2 y.2
    have hl := hGread (rep y) (juxtapose α β) _ (hα.juxtapose hβ)
      (isDomain_juxtapose (rep y).2 y.2 (rep y).2 hD (hβD _ (hdom y)))
    rw [h.mul, h.inverse_mul he, show (fun p : ↥W => (D + -dom y) p) =
      (fun p : ↥W => D p) + -(fun p : ↥W => dom y p) from rfl, hG, hneg] at hl
    show _ = χ (η y) * _
    calc χ α * G (fun p => D p)
        = χ α * χ (η y) * χ (η y) * G (fun p => D p) := by
          rw [mul_assoc (χ α), Int.units_mul_self, mul_one]
      _ = G (fun p => D p) * (G fun p => dom y p) * χ (η y) * G (fun p => D p) := by rw [hl]
      _ = (G (fun p => D p) * G (fun p => D p)) * ((G fun p => dom y p) * χ (η y)) := by ac_rfl
      _ = _ := by rw [Int.units_mul_self, one_mul, mul_comm]
  have := key (rep x) hr.symm (juxtapose (η x) φ) _ ((hη x).juxtapose hφ)
    (isDomain_juxtapose (rep x).2 x.2 y.2 (hdom x) hF)
  rw [h.mul, show (fun p : ↥W => (dom x + F) p) =
    (fun p : ↥W => dom x p) + fun p : ↥W => F p from rfl, hG] at this
  show χ φ = k x * k y * G fun p => F p
  rw [← this]
  show _ = χ (η x) * G (fun p => dom x p) *
    (χ (η x) * χ φ * ((G fun p => dom x p) * G fun p => F p)) * G fun p => F p
  calc χ φ = (χ (η x) * χ (η x)) * ((G fun p => dom x p) * G fun p => dom x p) *
        ((G fun p => F p) * G fun p => F p) * χ φ := by
        simp [Int.units_mul_self]
    _ = _ := by ac_rfl

end Signs

end FarFloer.Based

end
