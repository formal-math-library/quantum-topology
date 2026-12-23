import Canon.AlgebraicTopology.StableHomotopy.ReflectionComparison.TheorySpaces.Witnesses.SignMidpoint
import Canon.AlgebraicTopology.StableHomotopy.ReflectionPositive
import Canon.Lemmas.StableHomotopy.FundamentalLoopsIso
import Canon.Lemmas.StableHomotopy.SuspensionToShift
import Canon.Lemmas.StableHomotopy.ThomPoint

/-!
# The vectors of a Thom spectrum

A point of a Thom spectrum is the class `[p, A, v]` of a point `p`, a frame `A` and a vector `v` of
the unit disc. To forget all but the vector is a map to a sphere. On the span of (8.1) this map is
equivariant for the trivial action on the sphere, and it agrees with the same map on the positive
spectrum at the fixed point of the loops, where the line of the last vector of a frame has height
zero. In dimension one the positive spectrum retracts to the sphere.

## Main definitions

* `Supplements.vectorSpectrum n`: the spectrum of the spheres of dimension `q + n`.
* `Supplements.spectrumVector`, `Supplements.reflectionVector`: the two maps to it.

## Main statements

* `Supplements.incl_reflectionVector`: the two maps agree on the span of (8.1).
* `Supplements.exists_vectors`: the retraction in dimension one.
-/

open CategoryTheory Matrix StiefelThom SymmetryType SymmetryType.Stabilization
open scoped unitInterval

noncomputable section

namespace Supplements

variable {Γ P P' : Type} [Group Γ] [MulAction Γ P] {c : Bool} {m n N q q' : ℕ}

/-- The vector of a point of a disc bundle, in coordinates given by an isometry `g`. -/
def discVector (g : (Fin q ⊕ Fin N → ℝ) → Fin q' ⊕ Fin n → ℝ) (hg : ∀ v, g v ⬝ᵥ g v = v ⬝ᵥ v)
    (x : Disc P c q N m) : Disc Unit true q' n 0 :=
  ⟨((), 0, g x.1.2.2), Matrix.ext fun i => i.elim0, fun _ => funext fun i => i.elim0,
    (hg _).trans_le x.2.2.2⟩

/-- Points over a point without a frame are equal if their vectors are. -/
theorem disc_ext {x y : Disc Unit true q n 0} (h : x.1.2.2 = y.1.2.2) : x = y :=
  Subtype.ext (Prod.ext rfl (Prod.ext (funext fun _ => funext fun j => j.elim0) h))

/-- Moving the last coordinate to the front commutes with raising a vector. -/
theorem discVector_splitLast_raise (h : N = n + 1) (t : I) (x : Disc P c q N m) :
    discVector (splitLast h) (fun v => splitLast_dotProduct h v v) (Disc.raise t x) =
      Disc.raise t (discVector (splitLast h) (fun v => splitLast_dotProduct h v v) x) := by
  refine disc_ext ?_
  show splitLast h (snoc (fun i => √(1 - (2 * (t : ℝ) - 1) ^ 2) * x.1.2.2 i) (2 * (t : ℝ) - 1)) =
    snoc (fun i => √(1 - (2 * (t : ℝ) - 1) ^ 2) * splitLast h x.1.2.2 i) (2 * (t : ℝ) - 1)
  rw [splitLast_snoc]
  exact congrArg (snoc · _) (funext fun i => (splitLast_apply h _ i).trans
    (congrArg (_ * ·) (splitLast_apply h x.1.2.2 i).symm))

/-- At the midpoint the line of the last vector of a frame has height zero. -/
theorem discVector_splitLine (h : N = n + 1) (f : P → P') (sgn : P → ℤˣ) (x : Disc P true q N N) :
    discVector id (fun _ => rfl) (Disc.splitLine h f sgn GSpectrum.midpoint x) =
      discVector (splitLast h) (fun v => splitLast_dotProduct h v v) x := by
  refine disc_ext ?_
  show splitLast h (x.1.2.2 + (_ * lineHeight GSpectrum.midpoint x.1.2.2) • _) = splitLast h x.1.2.2
  rw [show lineHeight GSpectrum.midpoint x.1.2.2 = 0 by simp [lineHeight, GSpectrum.midpoint],
    mul_zero, zero_smul, add_zero]

/-- The spectrum of the discs of dimension `q + n` with their boundaries collapsed. -/
abbrev vectorSpectrum (n : ℕ) : SequentialSpectrum.{0} :=
  spectrum (1 : Unit →* orthogonalGroup (Fin 0) ℝ) Unit true n

/-- The vector of a point of a Thom space. -/
def spaceVector (ρ : Γ →* orthogonalGroup (Fin m) ℝ) (g : (Fin q ⊕ Fin N → ℝ) → Fin q' ⊕ Fin n → ℝ)
    (hg : ∀ v, g v ⬝ᵥ g v = v ⬝ᵥ v) : Space ρ P c N q → (vectorSpectrum n).space q' :=
  Quotient.map' (Sum.map (discVector g hg) id) (by
    rintro a b (h | ⟨γ, rfl⟩)
    · refine Or.inl ⟨?_, ?_⟩
      · rcases a with x | u
        exacts [(hg _).trans h.1, trivial]
      · rcases b with x | u
        exacts [(hg _).trans h.2, trivial]
    · exact Or.inr ⟨1, by rcases a with x | u <;> rfl⟩)

variable [TopologicalSpace P]

theorem continuous_spaceVector (ρ : Γ →* orthogonalGroup (Fin m) ℝ)
    {g : (Fin q ⊕ Fin N → ℝ) → Fin q' ⊕ Fin n → ℝ} (hg : ∀ v, g v ⬝ᵥ g v = v ⬝ᵥ v)
    (hc : Continuous g) : Continuous (spaceVector (P := P) (c := c) ρ g hg) :=
  Continuous.quotient_map' (Continuous.sumMap (Continuous.subtype_mk (continuous_const.prodMk
    (continuous_const.prodMk (hc.comp (continuous_snd.comp (continuous_snd.comp
      continuous_subtype_val))))) _) continuous_id) _

/-- The vectors of a Thom spectrum. -/
def spectrumVector (ρ : Γ →* orthogonalGroup (Fin m) ℝ) (P : Type) [TopologicalSpace P]
    [MulAction Γ P] (c : Bool) (n : ℕ) : spectrum ρ P c n ⟶ vectorSpectrum n where
  app _ := ⟨spaceVector ρ id fun _ => rfl, continuous_spaceVector ρ _ continuous_id⟩
  app_base _ := rfl
  app_structMap q t z := by
    induction z using Quotient.inductionOn with
    | _ a =>
      rcases a with x | u
      · exact congrArg (Space.mk _) (disc_ext rfl)
      · rfl

/-- The vectors of the Thom spectrum with reflection of frames of `n + 1` vectors, with the last
coordinate in front of the first ones. The reflection fixes them. -/
def reflectionVector {Γ₁ : Type} [Group Γ₁] [TopologicalSpace Γ₁] (h : N = n + 1)
    (ε : Γ →* ℤˣ) (ρ : Γ →* orthogonalGroup (Fin N) ℝ) (φ : Γ →* Γ₁) :
    reflectionSpectrum ε ρ φ true N ⟶ (GSpectrum.trivial ℤˣ).obj (vectorSpectrum n).shiftOne where
  hom :=
    { app := fun _ => ⟨spaceVector ρ (splitLast h) fun v => splitLast_dotProduct h v v,
        continuous_spaceVector ρ _ (continuous_splitLast h continuous_id)⟩
      app_base := fun _ => rfl
      app_structMap := fun q t z => by
        induction z using Quotient.inductionOn with
        | _ a =>
          rcases a with x | u
          · exact congrArg (Space.mk _) (discVector_splitLast_raise h t x)
          · rfl }
  hom_act q g z := by
    induction z using Quotient.inductionOn with
    | _ a => rcases a with x | u <;> rfl

/-- The vector of the loop of a point at its midpoint is the vector of the point. -/
theorem reflectionSplitLoop_signMidpoint {Γ' Γ₁ : Type} [Group Γ'] [MulAction Γ' P']
    [TopologicalSpace P'] [Group Γ₁] [TopologicalSpace Γ₁] (h : N = n + 1)
    {ρ : Γ →* orthogonalGroup (Fin N) ℝ} {ρ' : Γ' →* orthogonalGroup (Fin n) ℝ} {φ : Γ →* Γ'}
    {ε : Γ →* ℤˣ} {φ₁ : Γ →* Γ₁} (hρ : IsSplitBlock h ρ ρ' φ ε) {f : MilnorJoin Γ₁ → P'}
    (hf : ∀ γ e, f (φ₁ γ • e) = φ γ • f e) (hfc : Continuous f) :
    reflectionSplitLoop h hρ hf hfc ≫ GSpectrum.signMidpoint _ ≫ (GSpectrum.trivial ℤˣ).map
        (SequentialSpectrum.shiftOneMap (spectrumVector ρ' P' true n)) =
      reflectionVector h ε ρ φ₁ := by
  refine GSpectrum.hom_ext (SequentialSpectrum.hom_ext fun q z => ?_)
  induction z using Quotient.inductionOn with
  | _ a =>
    rcases a with x | u
    · exact congrArg (Space.mk _) (discVector_splitLine h (f ∘ Prod.fst) Prod.snd x)
    · rfl

/-- On the span of (8.1) the vector of a point of the bulk is the vector of its loop at the
midpoint. -/
theorem incl_reflectionVector {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
    {T : S.Stabilization} (L : T.ReflectionLift) (k : ℕ) :
    (L.span k).incl ≫ reflectionVector (by omega : m + 1 + k = m + k + 1) (sign (T.extendedRep k))
        (rotation (T.extendedRep k)) (T.extendedEmbedding k).toMonoidHom =
      (L.span k).proj ≫ GSpectrum.signMidpoint _ ≫ (GSpectrum.trivial ℤˣ).map
        (SequentialSpectrum.shiftOneMap
          (spectrumVector (T.lowerRep k).toMonoidHom (MilnorJoin (T.lowerGroup k)) true _)) := by
  refine Eq.trans ?_ (reflectionSplitLoop_signMidpoint _ (L.isSplitBlock_splittingRep k)
    (fun γ e => MilnorJoin.mapFun_smul _ γ e) (MilnorJoin.continuous_mapFun continuous_fst)).symm
  refine GSpectrum.hom_ext (SequentialSpectrum.hom_ext fun q z => ?_)
  induction z using Quotient.inductionOn with
  | _ a => rcases a with x | u <;> rfl

/-- In dimension one the vectors of the bulk and of the positive spectrum of (8.1) lie in a
suspension `W` of the sphere spectrum, which is a retract of the positive spectrum. -/
theorem exists_vectors {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (0 + 1) H}
    {T : S.Stabilization} (L : T.ReflectionLift) :
    ∃ (W : SequentialSpectrum.{0}) (E : (L.span 0).bulk ⟶ (GSpectrum.trivial ℤˣ).obj W)
      (c : (L.span 0).positive ⟶ W) (s : W ⟶ (L.span 0).positive),
      (L.span 0).incl ≫ E =
          (L.span 0).proj ≫ GSpectrum.signMidpoint _ ≫ (GSpectrum.trivial ℤˣ).map c ∧
        s ≫ c = 𝟙 W ∧ Nonempty (SequentialSpectrum.toHomotopyCategory.obj W ≅
          SequentialSpectrum.toHomotopyCategory.obj
            SequentialSpectrum.sphereSpectrum.{0}.suspension) := by
  have : MulAction.IsPretransitive Unit Unit := ⟨fun _ _ => ⟨1, Subsingleton.elim _ _⟩⟩
  let i : vectorSpectrum 0 ⟶ T.lowerSpectrum 0 :=
    spectrumMap (φ := (1 : Unit →* T.lowerGroup 0))
      (fun _ => Subtype.ext (Matrix.ext fun i => i.elim0)) (f := fun _ => MilnorJoin.vertex 1)
      (fun _ _ => (one_smul _ _).symm) continuous_const true
  refine ⟨_, _, _, SequentialSpectrum.shiftOneMap i, incl_reflectionVector L 0,
    SequentialSpectrum.hom_ext fun q z => ?_,
    ⟨(Localization.Construction.wIso (suspensionToShift Unit true _)
      (weakEquivalences_suspensionToShift _)).symm ≪≫ SequentialSpectrum.hoSuspension.mapIso
        ((thomFundamentalLoops _ () true).iso SequentialSpectrum.sphereFundamentalLoops)⟩⟩
  induction z using Quotient.inductionOn with
  | _ a =>
    rcases a with x | u
    · exact congrArg (Space.mk _) (disc_ext rfl)
    · rfl

end Supplements
