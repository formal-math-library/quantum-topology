/-
The suspension spectra of spaces and their pairings.
-/
import Canon.Lemmas.AlgebraicTopology.MappingConeWeakHausdorff
import Canon.Lemmas.AlgebraicTopology.Spectrum.OrthogonalHom
import Canon.Lemmas.ComplementaryLemmas.OrthogonalSmash.KProduct
import Canon.Lemmas.FurtherTheory.StolzTeichner.SphereOrthogonalRing
import Canon.Topology.Category.CompactlyGenerated.PointedClosed
import Canon.Topology.Constructions.SmashProduct

/-!
# The pairings of suspension spectra

The suspension spectrum of a space `A` has the levels `Sⁿ ∧ A₊`.  A function `f : A → B → C` gives
the pairing `(v ∧ a, w ∧ b) ↦ (v, w) ∧ f a b` of the suspension spectra.  It is continuous on the
compactly generated products of the levels if `f` is so on that of `A` and `B`.  It need not be
continuous on the ordinary products, even if `f` is: it is not so for the discrete spaces `ℕ` and
`ℕ → ℕ`.

## Main definitions

* `suspension`: the suspension spectrum of a space.
* `suspensionPairing`: the pairing given by a function of two variables.

## Main statements

* `kContinuous_suspensionPairing`: the pairing is continuous on compactly generated products.
-/

open CategoryTheory KTop MatrixGroupSpectrum OnePoint Topology

noncomputable section

namespace ComplementaryLemmas.OrthogonalSmash

/-- Two pairs in the wedge have the same class in the smash product. -/
theorem smash_sound {P Q : Type*} {p₀ : P} {q₀ : Q} {p p' : P} {q q' : Q} (h : p = p₀ ∨ q = q₀)
    (h' : p' = p₀ ∨ q' = q₀) : SmashProduct.mk p₀ q₀ p q = SmashProduct.mk p₀ q₀ p' q' :=
  Quot.sound ⟨h, h'⟩

/-- The product of finite points of spheres is their concatenation. -/
theorem sphereSmash_coe {n m k : ℕ} (h : n + m = k) (v : Fin n → ℝ) (w : Fin m → ℝ) :
    sphereSmash n m k h v w =
      ((Fin.append v w ∘ Fin.cast h.symm : Fin k → ℝ) : OnePoint (Fin k → ℝ)) := by
  subst h
  refine congrArg OnePoint.some (funext fun i => ?_)
  induction i using Fin.addCases <;> simp

/-- The suspension spectrum `Σ^∞ A₊`: its levels are `Sⁿ ∧ A₊`. -/
def suspension (A : Type) [TopologicalSpace A] : OrthogonalSpectrum.{0} where
  X n := SmashProduct (∞ : OnePoint (Fin n → ℝ)) (.inr () : A ⊕ Unit)
  base n := SmashProduct.base _ _
  act n C := Quot.map (Prod.map ((sphere ℝ).act n C) id) fun _ _ h =>
    ⟨h.1.imp_left (congrArg ((sphere ℝ).act n C)), h.2.imp_left (congrArg ((sphere ℝ).act n C))⟩
  σ n m k h x v := Quot.map (Prod.map (sphereSmash n m k h · v) id) (fun _ _ e =>
    ⟨e.1.imp_left (congrArg (sphereSmash n m k h · v)),
      e.2.imp_left (congrArg (sphereSmash n m k h · v))⟩) x
  act_one n := Quot.ind fun q => congrArg (Quot.mk _) (Prod.ext ((sphere ℝ).act_one n q.1) rfl)
  act_mul n C D := Quot.ind fun q =>
    congrArg (Quot.mk _) (Prod.ext ((sphere ℝ).act_mul n C D q.1) rfl)
  act_base _ _ := rfl
  continuous_act n := by
    have := OrthogonalSpectrum.compactSpace_orthogonalGroup n
    exact isQuotientMap_quot_mk.continuous_lift_prod_right (continuous_quot_mk.comp
      ((((sphere ℝ).continuous_act n).comp (continuous_fst.prodMk continuous_snd.fst)).prodMk
        continuous_snd.snd))
  continuous_σ n m k h := isQuotientMap_quot_mk.continuous_lift_prod_left (continuous_quot_mk.comp
    ((((sphere ℝ).continuous_σ n m k h).comp (continuous_fst.fst.prodMk continuous_snd)).prodMk
      continuous_fst.snd))
  σ_base _ _ _ _ _ := rfl
  σ_infty n m k h := Quot.ind fun q =>
    smash_sound (Or.inl ((sphere ℝ).σ_infty n m k h q.1)) (Or.inl rfl)
  σ_zero n := Quot.ind fun q => congrArg (Quot.mk _) (Prod.ext ((sphere ℝ).σ_zero n q.1) rfl)
  σ_assoc n m p k l h₁ h₂ := Quot.ind fun q a b =>
    congrArg (Quot.mk _) (Prod.ext ((sphere ℝ).σ_assoc n m p k l h₁ h₂ q.1 a b) rfl)
  σ_equivariant n m k h B B' C hC := Quot.ind fun q v =>
    congrArg (Quot.mk _) (Prod.ext ((sphere ℝ).σ_equivariant n m k h B B' C hC q.1 v) rfl)

variable {A B C : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]

/-- The point `v ∧ a` of `Sⁿ ∧ A₊`. -/
def point {n : ℕ} (v : OnePoint (Fin n → ℝ)) (a : A) : (suspension A).X n :=
  SmashProduct.mk _ _ v (.inl a)

theorem point_infty (n : ℕ) (a : A) :
    point (∞ : OnePoint (Fin n → ℝ)) a = (suspension A).base n :=
  smash_sound (Or.inl rfl) (Or.inl rfl)

/-- A point of `Sⁿ ∧ A₊` is `v ∧ a` or the basepoint. -/
theorem suspension_cases {n : ℕ} (x : (suspension A).X n) :
    x = (suspension A).base n ∨ ∃ (v : OnePoint (Fin n → ℝ)) (a : A), x = point v a := by
  induction x using Quot.ind with | mk q => ?_
  obtain ⟨v, a | a⟩ := q
  · exact Or.inr ⟨v, a, rfl⟩
  · exact Or.inl (smash_sound (Or.inr rfl) (Or.inl rfl))

/-- The points of `P⁺ ∧ A₊`, where `P⁺` is the one-point compactification, are the basepoint and the
points `v ∧ a` with `v ∈ P`. -/
theorem bijective_smash_plus (P A : Type) : Function.Bijective fun q : Option (P × A) =>
    q.elim (SmashProduct.base (∞ : OnePoint P) (.inr () : A ⊕ Unit)) fun r =>
      SmashProduct.mk _ _ (r.1 : OnePoint P) (.inl r.2) := by
  let f : OnePoint P × (A ⊕ Unit) → Option (P × A) := fun q =>
    q.1.elim none fun v => q.2.elim (fun a => Option.some (v, a)) fun _ => none
  have hf : ∀ q : OnePoint P × (A ⊕ Unit), (q.1 = ∞ ∨ q.2 = .inr ()) → f q = none := by
    rintro ⟨v, a⟩ (rfl | rfl)
    · rfl
    · induction v using OnePoint.rec <;> rfl
  refine Function.bijective_iff_has_inverse.2
    ⟨Quot.lift f fun q q' h => (hf q h.1).trans (hf q' h.2).symm, ?_, ?_⟩
  · rintro (_ | _) <;> rfl
  · refine Quot.ind fun ⟨v, a⟩ => ?_
    induction v using OnePoint.rec with
    | infty => exact smash_sound (Or.inl rfl) (Or.inl rfl)
    | coe v =>
      rcases a with a | a
      exacts [rfl, smash_sound (Or.inl rfl) (Or.inr rfl)]

/-- `S ∧ A₊` is a quotient of `S × A₊`. -/
theorem isQuotientMap_smash_plus {S : Type} [TopologicalSpace S] (s₀ : S) (A : Type)
    [TopologicalSpace A] : IsQuotientMap fun q : S × (A ⊕ Unit) =>
      Sum.elim (fun a => SmashProduct.mk s₀ (.inr () : A ⊕ Unit) q.1 (.inl a))
        (fun _ => SmashProduct.base _ _) q.2 := by
  have e : (fun q : S × (A ⊕ Unit) =>
      Sum.elim (fun a => SmashProduct.mk s₀ (.inr () : A ⊕ Unit) q.1 (.inl a))
        (fun _ => SmashProduct.base _ _) q.2) = Quot.mk _ := by
    funext ⟨v, a⟩
    rcases a with a | a
    exacts [rfl, smash_sound (Or.inl rfl) (Or.inr rfl)]
  exact (congrArg IsQuotientMap e).mpr isQuotientMap_quot_mk

/-- The points of `Sⁿ ∧ A₊` are the basepoint and the points `v ∧ a` with finite `v`. -/
theorem bijective_point (n : ℕ) : Function.Bijective fun q : Option ((Fin n → ℝ) × A) =>
    q.elim ((suspension A).base n) fun r => point (r.1 : OnePoint (Fin n → ℝ)) r.2 :=
  bijective_smash_plus _ A

/-- The levels of the suspension spectrum are quotients of `Sⁿ × A₊`. -/
theorem isQuotientMap_point (n : ℕ) : IsQuotientMap fun q : OnePoint (Fin n → ℝ) × (A ⊕ Unit) =>
    Sum.elim (point q.1) (fun _ => (suspension A).base n) q.2 :=
  isQuotientMap_smash_plus (∞ : OnePoint (Fin n → ℝ)) A

/-- `A₊ × B₊ → C₊`. -/
def plusMap (f : A → B → C) : A ⊕ Unit → B ⊕ Unit → C ⊕ Unit
  | .inl a, .inl b => .inl (f a b)
  | _, _ => .inr ()

section SmashPlus

variable {S T U : Type} {s₀ : S} {t₀ : T} {u₀ : U}

/-- The pairing `(S ∧ A₊) × (T ∧ B₊) → U ∧ C₊`, `(s ∧ a, t ∧ b) ↦ g s t ∧ f a b`. -/
def smashPlusMap (g : S → T → U) (hg : ∀ t, g s₀ t = u₀) (hg' : ∀ s, g s t₀ = u₀) (f : A → B → C)
    (x : SmashProduct s₀ (.inr () : A ⊕ Unit)) (y : SmashProduct t₀ (.inr () : B ⊕ Unit)) :
    SmashProduct u₀ (.inr () : C ⊕ Unit) :=
  Quot.lift₂ (fun p q => SmashProduct.mk _ _ (g p.1 q.1) (plusMap f p.2 q.2))
    (fun p q q' e => smash_sound
      (e.1.imp (fun e => by rw [e, hg']) fun e => by rw [e]; cases p.2 <;> rfl)
      (e.2.imp (fun e => by rw [e, hg']) fun e => by rw [e]; cases p.2 <;> rfl))
    (fun p p' q e => smash_sound
      (e.1.imp (fun e => by rw [e, hg]) fun e => by rw [e]; rfl)
      (e.2.imp (fun e => by rw [e, hg]) fun e => by rw [e]; rfl))
    x y

end SmashPlus

/-- The pairing `(v ∧ a, w ∧ b) ↦ (v, w) ∧ f a b`. -/
def suspensionPairing (f : A → B → C) (n m k : ℕ) (h : n + m = k) (x : (suspension A).X n)
    (y : (suspension B).X m) : (suspension C).X k :=
  smashPlusMap (s₀ := ∞) (t₀ := ∞) (u₀ := ∞) (sphereSmash n m k h) ((sphere ℝ).σ_base n m k h)
    ((sphere ℝ).σ_infty n m k h) f x y

/-- `A₊ × B₊ → C₊` is continuous on the compactly generated product if `A × B → C` is. -/
theorem kContinuous_plusMap {f : A → B → C} (hf : KContinuous.{0} fun p : A × B => f p.1 p.2) :
    KContinuous.{0} fun p : (A ⊕ Unit) × (B ⊕ Unit) => plusMap f p.1 p.2 := by
  have hi : IsClosedEmbedding (Prod.map Sum.inl Sum.inl : A × B → (A ⊕ Unit) × (B ⊕ Unit)) :=
    IsClosedEmbedding.inl.prodMap IsClosedEmbedding.inl
  have ho := (IsOpenEmbedding.inl.prodMap IsOpenEmbedding.inl :
    IsOpenEmbedding (Prod.map Sum.inl Sum.inl : A × B → (A ⊕ Unit) × (B ⊕ Unit))).isOpen_range
  intro K g
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : g x ∈ Set.range (Prod.map Sum.inl Sum.inl : A × B → (A ⊕ Unit) × (B ⊕ Unit))
  · exact (continuousOn_of_kContinuous hi (h := fun p => plusMap f p.1 p.2)
      (fun L e => continuous_inl.comp (hf e)) K g).continuousAt
        ((ho.preimage g.continuous).mem_nhds hx)
  · refine (continuousAt_const (y := (.inr () : C ⊕ Unit))).congr ?_
    filter_upwards [(hi.isClosed_range.isOpen_compl.preimage g.continuous).mem_nhds hx] with y hy
    rcases e : g y with ⟨a | a, b | b⟩
    · exact (hy ⟨(a, b), e.symm⟩).elim
    all_goals exact (congrArg (fun p : (A ⊕ Unit) × (B ⊕ Unit) => plusMap f p.1 p.2) e).symm

/-- `S × A₊` is compactly generated if `A` is and `S` is compact Hausdorff. -/
theorem isGeneratedBy_prod_plus (S A : Type) [TopologicalSpace S] [CompactSpace S] [T2Space S]
    [TopologicalSpace A] [IsGeneratedBy KTest.{0} A] : IsGeneratedBy KTest.{0} (S × (A ⊕ Unit)) :=
  have := isGeneratedBy_prod_compact (A ⊕ Unit) S
  (Homeomorph.prodComm (A ⊕ Unit) S).isQuotientMap.isGeneratedBy

/-- `Sⁿ × A₊` is compactly generated if `A` is. -/
theorem isGeneratedBy_sphere_plus (n : ℕ) (A : Type) [TopologicalSpace A]
    [IsGeneratedBy KTest.{0} A] : IsGeneratedBy KTest.{0} (OnePoint (Fin n → ℝ) × (A ⊕ Unit)) :=
  isGeneratedBy_prod_plus _ A

/-- The pairing of smash products is continuous on compactly generated products. -/
theorem kContinuous_smashPlusMap {S T U : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S]
    [TopologicalSpace T] [CompactSpace T] [T2Space T] [TopologicalSpace U] {s₀ : S} {t₀ : T}
    {u₀ : U} [IsGeneratedBy KTest.{0} A] [IsGeneratedBy KTest.{0} B] {g : S → T → U}
    (hg : ∀ t, g s₀ t = u₀) (hg' : ∀ s, g s t₀ = u₀) (hc : Continuous fun p : S × T => g p.1 p.2)
    {f : A → B → C} (hf : KContinuous.{0} fun p : A × B => f p.1 p.2) :
    KContinuous.{0} fun p : SmashProduct s₀ (.inr () : A ⊕ Unit) ×
      SmashProduct t₀ (.inr () : B ⊕ Unit) => smashPlusMap g hg hg' f p.1 p.2 := by
  have := isGeneratedBy_prod_plus S A
  have := isGeneratedBy_prod_plus T B
  exact kContinuous_quot_prod (S := S × (A ⊕ Unit)) (T := T × (B ⊕ Unit)) fun K e =>
    continuous_quot_mk.comp ((hc.comp (e.continuous.fst.fst.prodMk e.continuous.snd.fst)).prodMk
      (kContinuous_plusMap hf ⟨fun z => ((e z).1.2, (e z).2.2),
        e.continuous.fst.snd.prodMk e.continuous.snd.snd⟩))

/-- The pairing of the suspension spectra of two compactly generated spaces is continuous on the
compactly generated product of the levels. -/
theorem kContinuous_suspensionPairing [IsGeneratedBy KTest.{0} A] [IsGeneratedBy KTest.{0} B]
    {f : A → B → C} (hf : KContinuous.{0} fun p : A × B => f p.1 p.2) (n m k : ℕ)
    (h : n + m = k) : KContinuous.{0} fun p : (suspension A).X n × (suspension B).X m =>
      suspensionPairing f n m k h p.1 p.2 :=
  have hc : Continuous fun p : OnePoint (Fin n → ℝ) × OnePoint (Fin m → ℝ) =>
      sphereSmash n m k h p.1 p.2 := (sphere ℝ).continuous_σ n m k h
  kContinuous_smashPlusMap _ _ hc hf

/-- A weak Hausdorff space with a disjoint point is weak Hausdorff. -/
theorem weakHausdorffSpace_sum_unit (A : Type) [TopologicalSpace A] [WeakHausdorffSpace.{0} A] :
    WeakHausdorffSpace.{0} (A ⊕ Unit) := by
  refine ⟨fun K g => isClosed_sum_iff.2 ⟨?_, isClosed_discrete _⟩⟩
  have : CompactSpace (g ⁻¹' Set.range Sum.inl) :=
    isCompact_iff_compactSpace.1 (isClosed_range_inl.preimage g.continuous).isCompact
  choose s hs using fun x : g ⁻¹' Set.range Sum.inl => x.2
  have hsc : Continuous s := IsEmbedding.inl.continuous_iff.2 (by
    rw [show Sum.inl ∘ s = fun x : g ⁻¹' Set.range Sum.inl => g x from funext hs]
    exact g.continuous.comp continuous_subtype_val)
  convert WeakHausdorffSpace.isClosed_range (CompHaus.of (g ⁻¹' Set.range Sum.inl)) ⟨s, hsc⟩
  ext a
  exact ⟨fun ⟨k, hk⟩ => ⟨⟨k, a, hk.symm⟩, Sum.inl_injective ((hs _).trans hk)⟩,
    fun ⟨k, hk⟩ => ⟨k, (hs k).symm.trans (congrArg Sum.inl hk)⟩⟩

/-- `S ∧ A₊` is compactly generated if `A` is and `S` is compact Hausdorff. -/
theorem compactlyGeneratedSpace_smash_plus {S : Type} [TopologicalSpace S] [CompactSpace S]
    [T2Space S] (s₀ : S) (A : Type) [TopologicalSpace A] [IsGeneratedBy KTest.{0} A] :
    CompactlyGeneratedSpace (SmashProduct s₀ (.inr () : A ⊕ Unit)) :=
  have := isGeneratedBy_prod_plus S A
  (KTop.isGeneratedBy_iff _).1 (Quot.isGeneratedBy (Y := S × (A ⊕ Unit)))

/-- `S ∧ A₊` is weak Hausdorff if `A` is compactly generated and weak Hausdorff and `S` is compact
Hausdorff. -/
theorem weakHausdorffSpace_smash_plus {S : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S]
    (s₀ : S) (A : Type) [TopologicalSpace A] [IsGeneratedBy KTest.{0} A]
    [WeakHausdorffSpace.{0} A] :
    WeakHausdorffSpace.{0} (SmashProduct s₀ (.inr () : A ⊕ Unit)) := by
  have h1 := isGeneratedBy_prod_plus S A
  have h2 := weakHausdorffSpace_sum_unit A
  have h3 : CompactlyGeneratedSpace (S × (A ⊕ Unit)) := (KTop.isGeneratedBy_iff _).1 h1
  have h4 : WeakHausdorffSpace.{0} (S × (A ⊕ Unit)) := by
    have hS : WeakHausdorffSpace.{0} S := ⟨fun _ g => (isCompact_range g.continuous).isClosed⟩
    have hSg : IsGeneratedBy KTest.{0} S :=
      inferInstanceAs (IsGeneratedBy KTest.{0} (KTest.{0} (CompHaus.of S)))
    exact KTopStar.wh_of_jointly_injective (X := GeneratedByTopCat.of (S × (A ⊕ Unit)))
      (C := fun b : Bool => cond b (GeneratedByTopCat.of (X := KTest.{0}) S)
        (GeneratedByTopCat.of (A ⊕ Unit))) (fun b => by cases b; exacts [h2, hS])
      (fun b => match b with
        | true => KTop.mk Prod.fst continuous_fst
        | false => KTop.mk Prod.snd continuous_snd)
      fun x y h => Prod.ext (h true) (h false)
  have h5 : IsClosed ({.inr ()} : Set (A ⊕ Unit)) := by
    convert isClosed_range_inr (X := A) (Y := Unit)
    exact (Set.range_unique (f := (Sum.inr : Unit → A ⊕ Unit))).symm
  exact CollapseWeakHausdorff.weakHausdorffSpace_collapse
    (fun p : S × (A ⊕ Unit) => p.1 = s₀ ∨ p.2 = .inr ())
    ((isClosed_singleton.preimage continuous_fst).union (h5.preimage continuous_snd))

/-- The levels `Sⁿ ∧ A₊` are compactly generated if `A` is. -/
theorem compactlyGeneratedSpace_suspension (A : Type) [TopologicalSpace A]
    [IsGeneratedBy KTest.{0} A] (n : ℕ) : CompactlyGeneratedSpace ((suspension A).X n) :=
  compactlyGeneratedSpace_smash_plus (∞ : OnePoint (Fin n → ℝ)) A

/-- The levels `Sⁿ ∧ A₊` are weak Hausdorff if `A` is compactly generated and weak Hausdorff. -/
theorem weakHausdorffSpace_suspension (A : Type) [TopologicalSpace A] [IsGeneratedBy KTest.{0} A]
    [WeakHausdorffSpace.{0} A] (n : ℕ) : WeakHausdorffSpace.{0} ((suspension A).X n) :=
  weakHausdorffSpace_smash_plus (∞ : OnePoint (Fin n → ℝ)) A

end ComplementaryLemmas.OrthogonalSmash
