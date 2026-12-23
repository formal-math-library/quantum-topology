import Canon.Lemmas.InfinityCat.RelativeNerveKanFibration

/-!
# Arrows in the fibres of a relative nerve

Let `a : G ⟶ F` and `b : G ⟶ F'` be natural maps of diagrams of infinity-categories, such as the
source and the target of the arrows of a diagram. If their components form left fibrations, the
elements of the relative nerve of `G` with target in a space over the base are a left fibration over
the relative nerve of `F`.

## Main results

* `ComplementaryLemmas.FibreArrows.leftFibrations_nerveMapNat`: left fibrations of relative nerves.
* `ComplementaryLemmas.FibreArrows.leftFibrations_source`: elements with target in a space.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open InfinityCat.Monadicity
open Export (relativeNerve)

noncomputable section

namespace ComplementaryLemmas.FibreArrows

variable {I : Type u} [SmallCategory I] {F G F' : I ⥤ SSet.{u}} {K : SSet.{u}}

/-- **A natural map whose components are left fibrations gives a left fibration of relative
nerves.** -/
theorem leftFibrations_nerveMapNat (α : F ⟶ G) (hα : ∀ i, leftFibrations (α.app i)) :
    leftFibrations (nerveMapNat α) := by
  rintro _ _ _ ⟨i, hn⟩
  refine ⟨fun {σ τ} sq => ?_⟩
  obtain ⟨L, h₁, h₂⟩ := exists_lift_of_components α (last_mem_of_notMem_horn hn.ne) σ τ sq.w
    fun s t _ _ _ hst => by
      have sq' : CommSq s (Subcomplex.ι _) (α.app _) t := ⟨hst⟩
      have : sq'.HasLift := (hα _ _ ⟨i, hn⟩).sq_hasLift sq'
      exact ⟨sq'.lift, sq'.fac_left, sq'.fac_right⟩
  exact ⟨⟨⟨L, h₁, h₂⟩⟩⟩

/-- Maps to two relative nerves with the same projection come from one map to the relative nerve of
the product. -/
theorem exists_pair (u : K ⟶ relativeNerve F) (v : K ⟶ relativeNerve G)
    (h : u ≫ Export.relativeNerve.proj F = v ≫ Export.relativeNerve.proj G) :
    ∃ w : K ⟶ relativeNerve (F ⊗ G), w ≫ nerveMapNat (fst F G) = u ∧
      w ≫ nerveMapNat (snd F G) = v := by
  let φ : Family (u ≫ Export.relativeNerve.proj F) (F ⊗ G) :=
    { val := fun k a => ((Family.ofHom u rfl).val k a, (Family.ofHom v h.symm).val k a)
      compat := fun ψ a => Prod.ext ((Family.ofHom u rfl).compat ψ a)
        ((Family.ofHom v h.symm).compat ψ a) }
  have hφ := Family.ofHom_toHom φ
  refine ⟨φ.toHom, hom_ext (b := u ≫ Export.relativeNerve.proj F) rfl rfl fun k a => ?_,
    hom_ext (b := u ≫ Export.relativeNerve.proj F) rfl h.symm fun k a => ?_⟩
  · exact (Family.ofHom_nerveMapNat (fst F G) φ.toHom rfl k a).trans
      (congrArg (fun ψ : Family (u ≫ Export.relativeNerve.proj F) (F ⊗ G) => (ψ.val k a).1) hφ)
  · exact (Family.ofHom_nerveMapNat (snd F G) φ.toHom rfl k a).trans
      (congrArg (fun ψ : Family (u ≫ Export.relativeNerve.proj F) (F ⊗ G) => (ψ.val k a).2) hφ)

/-- The families of equal maps have equal values. -/
theorem val_congr {b : K ⟶ nerve I} {s s' : K ⟶ relativeNerve F} (e : s = s')
    (h : s ≫ Export.relativeNerve.proj F = b) (h' : s' ≫ Export.relativeNerve.proj F = b)
    {k : SimplexCategory} (a : K.obj (op k)) :
    (Family.ofHom s h).val k a = (Family.ofHom s' h').val k a := by
  subst e
  rfl

/-- Maps to the relative nerve of a product with the same components are equal. -/
theorem pair_ext {w w' : K ⟶ relativeNerve (F ⊗ G)}
    (h₁ : w ≫ nerveMapNat (fst F G) = w' ≫ nerveMapNat (fst F G))
    (h₂ : w ≫ nerveMapNat (snd F G) = w' ≫ nerveMapNat (snd F G)) : w = w' := by
  have h : w' ≫ Export.relativeNerve.proj (F ⊗ G) = w ≫ Export.relativeNerve.proj (F ⊗ G) :=
    congrArg (· ≫ Export.relativeNerve.proj F) h₁.symm
  refine hom_ext (b := w ≫ Export.relativeNerve.proj (F ⊗ G)) rfl h fun k a => Prod.ext ?_ ?_
  · exact (Family.ofHom_nerveMapNat (fst F G) w rfl k a).symm.trans
      ((val_congr h₁ rfl h a).trans (Family.ofHom_nerveMapNat (fst F G) w' h k a))
  · exact (Family.ofHom_nerveMapNat (snd F G) w rfl k a).symm.trans
      ((val_congr h₂ rfl h a).trans (Family.ofHom_nerveMapNat (snd F G) w' h k a))

variable {P S T : SSet.{u}}

/-- **Elements with target in a space.** Let `G` be a diagram over the product of the diagrams `F`
and `F'` by left fibrations, and let `c` be a map to the relative nerve of `F'` from a left
fibration over the base. The elements of the relative nerve of `G` with target in `c` are a left
fibration over the relative nerve of `F`, and over every simplicial set over it. -/
theorem leftFibrations_source {a : G ⟶ F} {b : G ⟶ F'}
    (hab : ∀ i, leftFibrations (lift (a.app i) (b.app i))) {c : S ⟶ relativeNerve F'}
    (hc : leftFibrations (c ≫ Export.relativeNerve.proj F')) {t : T ⟶ relativeNerve F}
    {p₁ : P ⟶ relativeNerve G} {p₂ : P ⟶ T ⊗ S}
    (sq : IsPullback p₁ p₂ (lift (nerveMapNat a) (nerveMapNat b)) (t ⊗ₘ c)) :
    leftFibrations (p₂ ≫ fst _ _) := by
  intro A B j hj
  refine ⟨fun {σ τ} comm => ?_⟩
  have h₁ : p₁ ≫ nerveMapNat a = (p₂ ≫ fst _ _) ≫ t := by
    simpa using congrArg (· ≫ fst _ _) sq.w
  have h₂ : p₁ ≫ nerveMapNat b = (p₂ ≫ snd _ _) ≫ c := by
    simpa using congrArg (· ≫ snd _ _) sq.w
  have hσ := comm.w
  rw [← Category.assoc] at hσ
  have comm₁ : CommSq (σ ≫ p₂ ≫ snd _ _) j (c ≫ Export.relativeNerve.proj F')
      (τ ≫ t ≫ Export.relativeNerve.proj F) := ⟨by
    have e : ((p₂ ≫ snd _ _) ≫ c) ≫ Export.relativeNerve.proj F' =
        ((p₂ ≫ fst _ _) ≫ t) ≫ Export.relativeNerve.proj F :=
      (congrArg (· ≫ Export.relativeNerve.proj F') h₂).symm.trans
        (congrArg (· ≫ Export.relativeNerve.proj F) h₁)
    rw [← reassoc_of% hσ]
    simpa using congrArg (σ ≫ ·) e⟩
  have := (hc _ hj).sq_hasLift comm₁
  obtain ⟨w, hw₁, hw₂⟩ := exists_pair (τ ≫ t) (comm₁.lift ≫ c) (by
    rw [Category.assoc, Category.assoc, comm₁.fac_right])
  have comm₂ : CommSq (σ ≫ p₁) j (nerveMapNat (lift a b)) w := ⟨pair_ext (by
    change (σ ≫ p₁) ≫ nerveMapNat a = _
    rw [Category.assoc, Category.assoc, hw₁, h₁, ← reassoc_of% hσ, Category.assoc]) (by
    change (σ ≫ p₁) ≫ nerveMapNat b = _
    rw [Category.assoc, Category.assoc, hw₂, h₂, comm₁.fac_left_assoc]
    simp)⟩
  have := (leftFibrations_nerveMapNat (lift a b) hab _ hj).sq_hasLift comm₂
  have ha : comm₂.lift ≫ nerveMapNat a = τ ≫ t :=
    (congrArg (· ≫ nerveMapNat (fst F F')) comm₂.fac_right).trans hw₁
  have hb : comm₂.lift ≫ nerveMapNat b = comm₁.lift ≫ c :=
    (congrArg (· ≫ nerveMapNat (snd F F')) comm₂.fac_right).trans hw₂
  have e : comm₂.lift ≫ lift (nerveMapNat a) (nerveMapNat b) =
      lift τ comm₁.lift ≫ (t ⊗ₘ c) := by
    rw [comp_lift, ha, hb, lift_map]
  refine ⟨⟨⟨sq.lift comm₂.lift (lift τ comm₁.lift) e, sq.hom_ext ?_ ?_, ?_⟩⟩⟩
  · rw [Category.assoc, sq.lift_fst, comm₂.fac_left]
  · rw [Category.assoc, sq.lift_snd, comp_lift, comm₁.fac_left, ← hσ]
    ext : 1 <;> simp
  · rw [sq.lift_snd_assoc, lift_fst]

end ComplementaryLemmas.FibreArrows

end
