import Canon.AlgebraicTopology.Quasicategory.TwoCategory.SymmetricMonoidal
import Canon.Lemmas.ComplementaryLemmas.CategoricalEquivalence
import Canon.Lemmas.ComplementaryLemmas.EndMonoid.GluedFibre
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SpacesProducts
import Canon.Lemmas.HigherCat.PowerRestriction

/-!
# Endomorphisms of an object form a monoidal category

Let `s` be an object of an (∞,2)-category `E`.  The value of `E.endMonoid s` at `[n]` consists of
the strings of `n` endomorphisms of `s`.  A string is the family of its `n` members: the Segal maps
of `E.endMonoid s` are equivalences.  So `E.endMonoid s` is a monoidal (∞,1)-category.

The proof removes one endomorphism at a time.  The strings in `E` are glued along objects.  A power
of the space of objects is glued in the same way.  So the homotopy fibre is a product.

## Main results

* `ComplementaryLemmas.EndMonoid.isEquivalence_endMonoid_step`: a string of `n + 1` endomorphisms is a
  string of `n` of them and one more.
* `ComplementaryLemmas.EndMonoid.isEquivalence_endMonoid_zero`: empty strings form a contractible space.
* `ComplementaryLemmas.EndMonoid.isEquivalence_endMonoid_segal`: the Segal maps are equivalences.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat Published2 SimplicialCategory
open SSet.DiscreteBisimplicial (powerπ powerLift powerLift_π map_powerπ power_hom_ext)

noncomputable section

namespace ComplementaryLemmas.EndMonoid

/-- The inclusion of the first `n + 1` vertices. -/
abbrev firstPart (n : ℕ) : ⦋n⦌ ⟶ ⦋n + 1⦌ :=
  SimplexCategory.mkHom (⟨Fin.castLE (by omega), fun _ _ h => h⟩ : Fin (n + 1) →o Fin (n + 1 + 1))

/-- The inclusion of the last edge. -/
abbrev lastEdge (n : ℕ) : ⦋1⦌ ⟶ ⦋n + 1⦌ :=
  SimplexCategory.mkHom (⟨Fin.natAdd n, fun _ _ h => Nat.add_le_add_left h _⟩ :
    Fin (1 + 1) →o Fin (n + 1 + 1))

section Power

variable (Z : SSet.{u})

/-- A factor of the power that is the value at `[n]`. -/
abbrev factor (n : ℕ) (i : Fin (n + 1)) : (cechNerveTerminalFrom Z) _⦋n⦌ ⟶ Z :=
  powerπ Z (j := op ⦋n⦌) i

/-- A power is glued from the power of the first factors and that of the last two. -/
theorem isPullback_power (n : ℕ) :
    IsPullback ((cechNerveTerminalFrom Z).map (firstPart n).op)
      ((cechNerveTerminalFrom Z).map (lastEdge n).op) (factor Z n (Fin.last n)) (factor Z 1 0) := by
  refine ⟨⟨(map_powerπ Z (firstPart n).op _).trans (map_powerπ Z (lastEdge n).op 0).symm⟩,
    ⟨PullbackCone.IsLimit.mk _ (fun s => powerLift (j := op ⦋n + 1⦌) (Fin.lastCases
      (s.snd ≫ factor Z 1 1) fun i => s.fst ≫ factor Z n i))
      (fun s => power_hom_ext fun i => ?_) (fun s => power_hom_ext fun i => ?_)
      fun s m h₁ h₂ => power_hom_ext fun i => ?_⟩⟩
  · rw [Category.assoc, map_powerπ, powerLift_π]
    exact Fin.lastCases_castSucc _
  · rw [Category.assoc, map_powerπ, powerLift_π]
    fin_cases i
    · exact (Fin.lastCases_castSucc (Fin.last n)).trans s.condition
    · exact Fin.lastCases_last
  · rw [powerLift_π]
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.lastCases_last, ← h₂, Category.assoc, map_powerπ]
      rfl
    | cast i =>
      rw [Fin.lastCases_castSucc, ← h₁, Category.assoc, map_powerπ]
      rfl

/-- A power of a Kan complex is a Kan complex. -/
instance [KanComplex Z] (n : SimplexCategoryᵒᵖ) : KanComplex ((cechNerveTerminalFrom Z).obj n) :=
  FoundationalLemmas.SigmaInfinity.kanComplex_pi fun _ => Z

/-- The projection of a power of a Kan complex to its last factor is an isofibration. -/
theorem isIsofibration_factor_last [KanComplex Z] (n : ℕ) :
    InfinityCat.IsIsofibration (factor Z n (Fin.last n)) := by
  have : KanComplex (∏ᶜ fun _ : Fin n => Z) :=
    FoundationalLemmas.SigmaInfinity.kanComplex_pi fun _ => Z
  let f : (cechNerveTerminalFrom Z) _⦋n⦌ ⟶ (∏ᶜ fun _ : Fin n => Z) ⊗ Z :=
    lift (Pi.lift fun i => factor Z n i.castSucc) (factor Z n (Fin.last n))
  have hf : IsIso f := by
    refine ⟨powerLift (j := op ⦋n⦌) (Fin.lastCases (snd _ _) fun i =>
      fst _ _ ≫ Pi.π (fun _ : Fin n => Z) i), power_hom_ext fun i => ?_,
      CartesianMonoidalCategory.hom_ext _ _ (Pi.hom_ext _ _ fun i => ?_) ?_⟩
    · rw [Category.assoc, powerLift_π, Category.id_comp]
      induction i using Fin.lastCases with
      | last => rw [Fin.lastCases_last, lift_snd]
      | cast i => rw [Fin.lastCases_castSucc, lift_fst_assoc, Pi.lift_π]
    · rw [Category.id_comp, Category.assoc, Category.assoc, lift_fst_assoc, Pi.lift_π, powerLift_π]
      exact Fin.lastCases_castSucc i
    · rw [Category.id_comp, Category.assoc, lift_snd, powerLift_π]
      exact Fin.lastCases_last
  have h := (isIsofibration_isoMap f).trans (isIsofibration_snd (∏ᶜ fun _ : Fin n => Z) Z)
  rwa [lift_snd] at h

/-- A power of a Kan complex is glued up to equivalence. -/
theorem exists_isEquivalence_power [KanComplex Z] (n : ℕ) :
    ∃ t : (cechNerveTerminalFrom Z) _⦋n + 1⦌ ⟶ comma (factor Z n (Fin.last n)) (factor Z 1 0),
      IsEquivalence t ∧ commaCylinder t = fst _ _ ≫ factor Z (n + 1) (Fin.last n).castSucc ∧
      t ≫ comma.toProd _ _ = lift ((cechNerveTerminalFrom Z).map (firstPart n).op)
        ((cechNerveTerminalFrom Z).map (lastEdge n).op) := by
  have sq := isPullback_power Z n
  refine ⟨sq.isoPullback.hom ≫ StrictPullback.constantPaths _ _, ?_, ?_, ?_⟩
  · exact (isEquivalence_of_isIso _).comp (StrictPullback.isEquivalence_constantPaths
      ((SSet.isIsofibration_iff_infinityCat _).2 (isIsofibration_factor_last Z n)) _)
  · rw [commaCylinder_comp, StrictPullback.commaCylinder_constantPaths, whiskerRight_fst_assoc,
      sq.isoPullback_hom_fst_assoc, map_powerπ]
    rfl
  · rw [Category.assoc, StrictPullback.constantPaths_toProd, comp_lift, sq.isoPullback_hom_fst,
      sq.isoPullback_hom_snd]

end Power

section Step

/-- The cylinder of a map to a comma object whose arrows are constant. -/
theorem commaCylinder_eq_of_const {T E F B : SSet.{u}} {p : E ⟶ B} {q : F ⟶ B} {f : T ⟶ comma p q}
    {P : T ⟶ B} (h : f ≫ comma.toArrow p q = P ≫ B.toEHomStdSimplexZero ≫
      eHomWhiskerRight SSet (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) _) :
    commaCylinder f = fst _ _ ≫ P := by
  have h₁ : f ≫ comma.toArrow p q = MonoidalClosed.curry (snd Δ[1] T ≫ P) :=
    h.trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ eHomWhiskerRight SSet _ B)
      (comp_toEHomStdSimplexZero_eq P)).trans ((curry_comp_eHomWhiskerRight_eq _ _).trans
        (congrArg MonoidalClosed.curry ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ P) (whiskerRight_snd _ _)))))))
  exact (congrArg (lift (snd T Δ[1]) (fst T Δ[1]) ≫ ·) ((congrArg MonoidalClosed.uncurry h₁).trans
    (MonoidalClosed.uncurry_curry _))).trans (lift_snd_assoc _ _ _)

variable {E : SimplicialObject SSet.{u}} (hE : E.IsInfinityTwoCategory) (s : (E _⦋0⦌) _⦋0⦌)

include hE in
/-- **Strings of endomorphisms.** A string of `n + 1` endomorphisms is a string of `n` of them and
one more. -/
theorem isEquivalence_endMonoid_step (n : ℕ) :
    IsEquivalence (lift ((E.endMonoid s).map (firstPart n).op)
      ((E.endMonoid s).map (lastEdge n).op)) := by
  have := hE.quasicategory
  have := hE.kanComplex_zero
  obtain ⟨σ, hσ, hσ', hσe⟩ := hE.segal n 1
  obtain ⟨t, ht, ht', htp⟩ := exists_isEquivalence_power (E _⦋0⦌) n
  have hc : Quasicategory (comma (E.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)).op)
      (E.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)) :=
    (FieldTheoryResults.DefectTriple.isIsofibration_comma_toProd _ _).1
  have hp : ∀ (m : ℕ) (i : Fin (m + 1)), (seqObjects E).app (op ⦋m⦌) ≫ factor (E _⦋0⦌) m i =
      E.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op := fun m i => Pi.lift_π _ _
  refine isEquivalence_lift_map ((hp n _).trans (Category.comp_id _).symm)
    ((hp 1 _).trans (Category.comp_id _).symm) (isCategoricalEquivalence_iff_isEquivalence.1 hσe) ht
    (comma_hom_ext ?_ ?_) hσ htp ((seqObjects E).naturality (firstPart n).op)
    ((seqObjects E).naturality (lastEdge n).op) ((constObjects s).naturality (firstPart n).op)
    ((constObjects s).naturality (lastEdge n).op)
  · refine (commaCylinder_eq_of_const (P := E.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌
      (Fin.natAdd n (0 : Fin (1 + 1)))).op) ?_).trans ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (σ ≫ ·) ((CommaObject.map_toArrow _ _ _ _
        _).trans ((congrArg _ (eHomWhiskerLeft_id SSet Δ[1] _)).trans
          (Category.comp_id _)))).trans hσ')
    · rw [commaCylinder_comp, ht', whiskerRight_fst_assoc, hp]
      rfl
  · refine (Category.assoc _ _ _).trans ((congrArg (σ ≫ ·) (CommaObject.map_toProd _ _ _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hσ).trans ((lift_map _ _ _ _).trans
        (Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) htp).trans
          (comp_lift _ _ _))).symm)))))
    exact congrArg₂ lift ((seqObjects E).naturality (firstPart n).op)
      ((seqObjects E).naturality (lastEdge n).op)

include hE in
/-- **Empty strings of endomorphisms** form a contractible space. -/
theorem isEquivalence_endMonoid_zero :
    IsEquivalence (stdSimplex.isTerminalObj₀.from ((E.endMonoid s) _⦋0⦌)) := by
  have := HomInitial.quasicategory_point.{u}
  have := hE.kanComplex_zero
  have ho : (seqObjects E).app (op ⦋0⦌) ≫ factor (E _⦋0⦌) 0 0 = 𝟙 _ := by
    refine (Pi.lift_π _ _).trans (Eq.trans ?_ (E.map_id _))
    exact congrArg E.map (congrArg Quiver.Hom.op (Subsingleton.elim _ _))
  have : IsIso ((seqObjects E).app (op ⦋0⦌)) := ⟨factor (E _⦋0⦌) 0 0, ho, power_hom_ext fun i => by
    obtain rfl := Subsingleton.elim (α := Fin 1) 0 i
    rw [Category.assoc]
    exact (congrArg (factor (E _⦋0⦌) 0 0 ≫ ·) ho).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm)⟩
  have h := (CommaObject.isEquivalence_map (p := (seqObjects E).app (op ⦋0⦌))
    (q := (constObjects s).app (op ⦋0⦌)) (p' := 𝟙 _) (q' := (constObjects s).app (op ⦋0⦌))
    (isEquivalence_of_isIso ((seqObjects E).app (op ⦋0⦌)))
    (isEquivalence_of_isIso (𝟙 (Δ[0] : SSet.{u}))) (isEquivalence_of_isIso (𝟙 _)) rfl
    ((Category.id_comp _).trans (Category.comp_id _).symm)).comp
      (isEquivalence_toPoint ((constObjects s).app (op ⦋0⦌)))
  rwa [stdSimplex.isTerminalObj₀.hom_ext (CommaObject.map _ _ _ _ _ ≫ _)
    (stdSimplex.isTerminalObj₀.from _)] at h

/-- A family of `n` and one more, as a family of `n + 1`. -/
abbrev powerSnoc (A : SSet.{u}) (n : ℕ) :
    (∏ᶜ fun _ : Fin n => A) ⊗ A ⟶ ∏ᶜ fun _ : Fin (n + 1) => A :=
  Pi.lift (Fin.lastCases (snd _ _) fun i => fst _ _ ≫ Pi.π (fun _ : Fin n => A) i)

/-- A power with one factor more. -/
theorem isIso_powerSnoc (A : SSet.{u}) (n : ℕ) : IsIso (powerSnoc A n) := by
  refine ⟨lift (Pi.lift fun i => Pi.π (fun _ : Fin (n + 1) => A) i.castSucc)
    (Pi.π (fun _ : Fin (n + 1) => A) (Fin.last n)),
    CartesianMonoidalCategory.hom_ext _ _ (Pi.hom_ext _ _ fun i => ?_) ?_,
    Pi.hom_ext _ _ fun i => ?_⟩
  · rw [Category.assoc, Category.assoc, lift_fst_assoc, Pi.lift_π, Pi.lift_π, Category.id_comp]
    exact Fin.lastCases_castSucc i
  · rw [Category.assoc, lift_snd, Pi.lift_π, Category.id_comp]
    exact Fin.lastCases_last
  · rw [Category.assoc, Pi.lift_π, Category.id_comp]
    induction i using Fin.lastCases with
    | last => rw [Fin.lastCases_last, lift_snd]
    | cast i => rw [Fin.lastCases_castSucc, lift_fst_assoc, Pi.lift_π]

include hE in
/-- **Endomorphisms of an object form a monoidal category.** The Segal maps are equivalences: a
string of `n` endomorphisms is a family of `n` endomorphisms. -/
theorem isEquivalence_endMonoid_segal (n : ℕ) : IsEquivalence
    (Pi.lift fun i : Fin n => (E.endMonoid s).map (SimplexCategory.mkOfSucc i).op) := by
  induction n with
  | zero =>
    have := HomInitial.quasicategory_point.{u}
    have : IsIso (Pi.lift (fun i : Fin 0 => i.elim0) :
        Δ[0] ⟶ ∏ᶜ fun _ : Fin 0 => (E.endMonoid s) _⦋1⦌) :=
      ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _,
        Pi.hom_ext _ _ fun i => i.elim0⟩
    have h := (isEquivalence_endMonoid_zero hE s).comp (isEquivalence_of_isIso (Pi.lift
      (fun i : Fin 0 => i.elim0) : Δ[0] ⟶ ∏ᶜ fun _ : Fin 0 => (E.endMonoid s) _⦋1⦌))
    rwa [Pi.hom_ext (_ ≫ Pi.lift _) (Pi.lift _) fun i => i.elim0] at h
  | succ n ih =>
    have := isIso_powerSnoc ((E.endMonoid s) _⦋1⦌) n
    obtain ⟨_, -⟩ := id (isEquivalence_endMonoid_step hE s 0)
    have h := (isEquivalence_endMonoid_step hE s n).comp (LanglandsTheory.isEquivalence_tensorHom ih
      (isEquivalence_of_isIso (𝟙 _)))
    obtain ⟨-, _, -⟩ := id h
    refine (congrArg IsEquivalence (Pi.hom_ext _ _ fun i => ?_)).mp
      (h.comp (isEquivalence_of_isIso (powerSnoc _ n)))
    rw [Category.assoc, Category.assoc, Pi.lift_π, Pi.lift_π]
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.lastCases_last, tensorHom_snd, lift_snd_assoc, Category.comp_id]
      exact congrArg (fun f => (E.endMonoid s).map (Quiver.Hom.op f)) (by
        ext i : 3
        fin_cases i <;> rfl)
    | cast i =>
      rw [Fin.lastCases_castSucc, tensorHom_fst_assoc, lift_fst_assoc, Pi.lift_π]
      exact ((E.endMonoid s).map_comp _ _).symm.trans
        (congrArg (fun f => (E.endMonoid s).map (Quiver.Hom.op f)) (by
          ext i : 3
          fin_cases i <;> rfl))

end Step

end ComplementaryLemmas.EndMonoid
