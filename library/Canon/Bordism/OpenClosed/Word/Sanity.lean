/-
Tests for the category of sequences of circles and intervals.
-/
import Canon.Bordism.OpenClosed.Word
import Canon.Bordism.OpenClosed.Category.Sanity
import Canon.Bordism.OpenClosed.Curve.Sanity
import Canon.Bordism.OpenClosed.Cylinder.Sanity
import Canon.Lemmas.OpenClosedBordism.GluingComponents
import Canon.Lemmas.OpenClosedTFT.Marked.WordCalculus
import Canon.Lemmas.OpenClosedTFT.Marked.WordPermutation

/-!
# Tests for `2Cob^ext`

The letter `0` is the circle and `1` the interval, the tensor product is concatenation with
identities as associator and unitors, and on morphisms it is the free union of cobordisms.  The
symmetry of two circles, and that of two intervals, is not the identity; the symmetry is involutive,
and the permutation `(234)` of `(1, 0, 0, 1)` gives a morphism to `(1, 1, 0, 0)` made of two
exchanges of neighbours.  Every bijection of the circles and of the intervals of two sequences is
realised by exactly one morphism permuting the components of the cylinder, exchanges are the
morphisms of the block permutations, and the morphisms compose as the permutations do, which is
law (3.21).
-/

noncomputable section

namespace OpenClosedWord.WordSanity

open CategoryTheory MonoidalCategory OpenClosedTFT

theorem tensor_seq (v w : OpenClosedWord) :
    (monoidalCategory.tensorObj v w).seq = v.seq ++ w.seq :=
  rfl

theorem tensorUnit_seq : monoidalCategory.tensorUnit.seq = [] :=
  rfl

theorem associator_eq (u v w : OpenClosedWord) :
    (monoidalCategory.associator u v w).hom = eqToHom (OpenClosedWord.ext (List.append_assoc u.seq v.seq w.seq)) :=
  rfl

/-- Every sequence is empty or begins with a circle or with an interval. -/
theorem eq_tensorUnit_or_tensor (w : OpenClosedWord) :
    w = 𝟙_ OpenClosedWord ∨ ∃ u, w = circle ⊗ u ∨ w = interval ⊗ u := by
  obtain ⟨_ | ⟨a, l⟩⟩ := w
  · exact Or.inl rfl
  · refine Or.inr ⟨⟨l⟩, ?_⟩
    fin_cases a
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem circle_tensor_interval_seq :
    (monoidalCategory.tensorObj circle interval).seq = [0, 1] :=
  rfl

theorem forget_braiding (v w : OpenClosedWord) :
    forget.map (β_ v w).hom =
      (tensorIso v w).inv ≫ (β_ v.toCurve w.toCurve).hom ≫ (tensorIso w v).hom :=
  forget_exchange v w

theorem braiding_circle_ne_id : (β_ circle circle).hom ≠ 𝟙 (circle ⊗ circle) := by
  intro h
  have h' := congrArg forget.map h
  rw [forget_braiding, forget.map_id] at h'
  have e : (β_ circle.toCurve circle.toCurve).hom = 𝟙 _ := by
    have h₂ := congrArg (fun t => (tensorIso circle circle).hom ≫ t ≫ (tensorIso circle circle).inv) h'
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] at h₂
    exact h₂.trans ((congrArg ((tensorIso circle circle).hom ≫ ·) (Category.id_comp _)).trans
      (tensorIso circle circle).hom_inv_id)
  have e' : (β_ CompactOrientedCurve.circle CompactOrientedCurve.circle).hom = 𝟙 _ := by
    let r : circle.toCurve ≅ CompactOrientedCurve.circle := ρ_ CompactOrientedCurve.circle
    have n := BraidedCategory.braiding_naturality r.hom r.hom
    rw [e, Category.id_comp] at n
    rw [← cancel_epi (r.hom ⊗ₘ r.hom)]
    simpa using n
  exact OpenClosedBordism.CategorySanity.exchange_ne_id
    (Manifold.OverHalfSpace.diffeomorph 1 Circle (⊤ : ℕ∞) 1) e'

theorem leftUnitor_eq (v : OpenClosedWord) :
    (monoidalCategory.leftUnitor v).hom = eqToHom (OpenClosedWord.ext (List.nil_append v.seq)) :=
  rfl

theorem rightUnitor_eq (v : OpenClosedWord) :
    (monoidalCategory.rightUnitor v).hom = eqToHom (OpenClosedWord.ext (List.append_nil v.seq)) :=
  rfl

theorem forget_tensorHom_mk {v v' w w' : OpenClosedWord}
    (W : OpenClosedBordism v.toCurve v'.toCurve) (V : OpenClosedBordism w.toCurve w'.toCurve) :
    forget.map (monoidalCategory.tensorHom (homMk (OpenClosedBordism.Hom.mk W))
        (homMk (OpenClosedBordism.Hom.mk V))) =
      (CompactOrientedCurve.ofSeqTensorIso v.seq w.seq).inv ≫
          OpenClosedBordism.Hom.mk (W.sum V) ≫
        (CompactOrientedCurve.ofSeqTensorIso v'.seq w'.seq).hom :=
  fullyFaithfulForget.map_preimage _

theorem forget_tensorHom_endomorphisms (v : OpenClosedWord) (f g : v ⟶ v) :
    forget.map (monoidalCategory.tensorHom f g) = (CompactOrientedCurve.ofSeqTensorIso v.seq v.seq).inv ≫
      (forget.map f ⊗ₘ forget.map g) ≫ (CompactOrientedCurve.ofSeqTensorIso v.seq v.seq).hom :=
  fullyFaithfulForget.map_preimage _

theorem forget_whiskerLeft_mk {u v v' : OpenClosedWord}
    (W : OpenClosedBordism v.toCurve v'.toCurve) :
    forget.map (monoidalCategory.whiskerLeft u (homMk (OpenClosedBordism.Hom.mk W))) =
      (CompactOrientedCurve.ofSeqTensorIso u.seq v.seq).inv ≫
        OpenClosedBordism.Hom.mk ((OpenClosedBordism.cylinder u.toCurve).sum W) ≫
        (CompactOrientedCurve.ofSeqTensorIso u.seq v'.seq).hom := by
  rw [← id_tensorHom]
  exact forget_tensorHom_mk (OpenClosedBordism.cylinder u.toCurve) W

theorem braiding_braiding (v w : OpenClosedWord) :
    (β_ v w).hom ≫ (β_ w v).hom = 𝟙 (v ⊗ w) :=
  SymmetricCategory.symmetry v w

theorem permutation_234 :
    ∃ f : (⟨[1, 0, 0, 1]⟩ : OpenClosedWord) ⟶ ⟨[1, 1, 0, 0]⟩,
      f = interval ◁ (β_ (circle ⊗ circle) interval).hom ∧
      f = interval ◁ ((α_ circle circle interval).hom ≫ circle ◁ (β_ circle interval).hom ≫
        (α_ circle interval circle).inv ≫ (β_ circle interval).hom ▷ circle ≫
        (α_ interval circle circle).hom) :=
  ⟨interval ◁ (β_ (circle ⊗ circle) interval).hom, rfl,
    congrArg (interval ◁ ·) (BraidedCategory.braiding_tensor_left_hom circle circle interval)⟩

theorem braiding_interval_ne_id : (β_ interval interval).hom ≠ 𝟙 (interval ⊗ interval) := by
  intro h
  have h' := congrArg forget.map h
  rw [forget_braiding, forget.map_id] at h'
  have e : (β_ interval.toCurve interval.toCurve).hom = 𝟙 _ := by
    have h₂ := congrArg
      (fun t => (tensorIso interval interval).hom ≫ t ≫ (tensorIso interval interval).inv) h'
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] at h₂
    exact h₂.trans ((congrArg ((tensorIso interval interval).hom ≫ ·) (Category.id_comp _)).trans
      (tensorIso interval interval).hom_inv_id)
  have e' : (β_ CompactOrientedCurve.interval CompactOrientedCurve.interval).hom = 𝟙 _ := by
    let r : interval.toCurve ≅ CompactOrientedCurve.interval := ρ_ CompactOrientedCurve.interval
    have n := BraidedCategory.braiding_naturality r.hom r.hom
    rw [e, Category.id_comp] at n
    rw [← cancel_epi (r.hom ⊗ₘ r.hom)]
    simpa using n
  exact OpenClosedBordism.CategorySanity.interval_exchange_ne_id e'

/-- The target of the exchange of two parts is the source with its entries permuted cyclically by
the length of the first part. -/
theorem exchange_target_seq (v w : OpenClosedWord) :
    (w ⊗ v).seq = (v ⊗ w).seq.rotate v.seq.length :=
  (List.rotate_append_length_eq v.seq w.seq).symm

/-- Exchanges of neighbours satisfy the braid relation. -/
theorem braid_relation (u v w : OpenClosedWord) :
    (α_ u v w).inv ≫ (β_ u v).hom ▷ w ≫ (α_ v u w).hom ≫ v ◁ (β_ u w).hom ≫ (α_ v w u).inv ≫
        (β_ v w).hom ▷ u ≫ (α_ w v u).hom =
      u ◁ (β_ v w).hom ≫ (α_ u w v).inv ≫ (β_ u w).hom ▷ v ≫ (α_ w u v).hom ≫
        w ◁ (β_ u v).hom :=
  BraidedCategory.yang_baxter u v w

/-- Exchanges of disjoint pairs of neighbours commute. -/
theorem braiding_commute (u v w x : OpenClosedWord) :
    (u ⊗ v) ◁ (β_ w x).hom ≫ (β_ u v).hom ▷ (x ⊗ w) =
      (β_ u v).hom ▷ (w ⊗ x) ≫ (v ⊗ u) ◁ (β_ w x).hom :=
  whisker_exchange _ _

theorem exchange_circle_ne_id : (symmetricCategory.exchange circle circle).hom ≠ 𝟙 (circle ⊗ circle) :=
  braiding_circle_ne_id

theorem exchange_interval_ne_id : (symmetricCategory.exchange interval interval).hom ≠ 𝟙 (interval ⊗ interval) :=
  braiding_interval_ne_id

theorem braiding_eq_exchange (v w : OpenClosedWord) : (β_ v w).hom = (symmetricCategory.exchange v w).hom :=
  rfl

/-- The exchange sends each component of the first part to the same component, listed last. -/
theorem braiding_joins {v w : OpenClosedWord}
    {V : _root_.OpenClosedBordism (v.toCurve.sum w.toCurve) (w.toCurve.sum v.toCurve)}
    (h : _root_.OpenClosedBordism.Hom.mk V = (tensorIso v w).hom ≫ forget.map (β_ v w).hom ≫ (tensorIso w v).inv)
    (x : v.toCurve.carrier) :
    Joined (V.inEnd (Sum.inl x)) (V.outEnd (Sum.inr x)) := by
  have key : ∀ {A B P Q : CompactOrientedCurve} (s : A ≅ P) (t : B ≅ Q) (b : A ⟶ B),
      s.hom ≫ (s.inv ≫ b ≫ t.hom) ≫ t.inv = b := by simp
  have h' : _root_.OpenClosedBordism.Hom.mk V = (β_ v.toCurve w.toCurve).hom := by
    rw [h, forget_braiding]
    exact key (tensorIso v w) (tensorIso w v) _
  have e : V.Equiv (_root_.OpenClosedBordism.ofDiffeo (CompactOrientedCurve.sumComm _ _)
      (CompactOrientedCurve.preserves_sumComm v.toCurve w.toCurve)) :=
    _root_.OpenClosedBordism.Hom.mk_eq_mk_iff.1 h'
  exact (e.joined_iff (Sum.inl x) (Sum.inr x)).2
      (_root_.OpenClosedBordism.CylinderSanity.joined_inEnd_outEnd (v.toCurve.sum w.toCurve) (Sum.inl x))

/-- As in (3.18), a rearrangement of a sequence is the target of an isomorphism from it, made of
exchanges of neighbours. -/
theorem nonempty_iso_of_perm {l m : List (Fin 2)} (h : l.Perm m) :
    Nonempty ((⟨l⟩ : OpenClosedWord) ≅ ⟨m⟩) := by
  induction h with
  | nil => exact ⟨Iso.refl _⟩
  | cons a _ ih => exact ⟨whiskerLeftIso (⟨[a]⟩ : OpenClosedWord) ih.some⟩
  | swap a b l => exact ⟨whiskerRightIso (β_ (⟨[b]⟩ : OpenClosedWord) ⟨[a]⟩) ⟨l⟩⟩
  | trans _ _ ih ih' => exact ⟨ih.some ≪≫ ih'.some⟩

/-- The exchange of two parts permutes the components as the exchange of two blocks does. -/
theorem braiding_permutes (v w : OpenClosedWord) :
    Permutes (β_ v w).hom
      ((Circles.append v.seq w.seq).trans ((Equiv.sumComm _ _).trans
        (Circles.append w.seq v.seq).symm))
      ((Intervals.append v.seq w.seq).trans ((Equiv.sumComm _ _).trans
        (Intervals.append w.seq v.seq).symm)) :=
  Permutes.braiding v w

/-- As in (3.19), every permutation of the components is the action of exactly one morphism that
permutes the components of the cylinder. -/
theorem existsUnique_permutes {v w : OpenClosedWord} (σ : Circles v.seq ≃ Circles w.seq)
    (τ : Intervals v.seq ≃ Intervals w.seq) : ∃! f : v ⟶ w, Permutes f σ τ := by
  obtain ⟨f, -, hf, hd⟩ := exists_permutation ⊤ (fun _ => trivial) (fun _ => trivial)
    (fun _ _ => trivial) (fun _ _ => trivial) σ τ
  exact ⟨f, hf, fun g hg => eq_of_hasData hg.hasData hd⟩

/-- The permutations of components compose as (3.21) requires. -/
theorem permutes_comp_eq {u v w : OpenClosedWord} {f : u ⟶ v} {g : v ⟶ w} {h : u ⟶ w}
    {σ : Circles u.seq ≃ Circles v.seq} {τ : Intervals u.seq ≃ Intervals v.seq}
    {σ' : Circles v.seq ≃ Circles w.seq} {τ' : Intervals v.seq ≃ Intervals w.seq}
    (hf : Permutes f σ τ) (hg : Permutes g σ' τ') (hh : Permutes h (σ.trans σ') (τ.trans τ')) :
    f ≫ g = h :=
  eq_of_hasData (hf.comp hg).hasData hh.hasData

/-- As in (3.19) and (3.21), there is one family of morphisms, one for each permutation of the
components, each permuting the cylinder accordingly; the trivial permutation gives the identity,
their composites are those of the products of the permutations, and the one of the exchange of two
blocks is the symmetry. -/
theorem exists_permutation_family :
    ∃ P : ∀ (v w : OpenClosedWord), (Circles v.seq ≃ Circles w.seq) →
        (Intervals v.seq ≃ Intervals w.seq) → (v ⟶ w),
      (∀ v w σ τ, Permutes (P v w σ τ) σ τ) ∧
      (∀ v, P v v (Equiv.refl _) (Equiv.refl _) = 𝟙 v) ∧
      (∀ u v w σ τ σ' τ', P u v σ τ ≫ P v w σ' τ' = P u w (σ.trans σ') (τ.trans τ')) ∧
      ∀ v w, P (v ⊗ w) (w ⊗ v)
          ((Circles.append v.seq w.seq).trans ((Equiv.sumComm _ _).trans
            (Circles.append w.seq v.seq).symm))
          ((Intervals.append v.seq w.seq).trans ((Equiv.sumComm _ _).trans
            (Intervals.append w.seq v.seq).symm)) = (β_ v w).hom := by
  choose P hP hU using fun (v w : OpenClosedWord) σ τ => existsUnique_permutes (v := v) (w := w) σ τ
  exact ⟨P, hP, fun v => (hU v v _ _ _ (Permutes.id v)).symm,
    fun u v w σ τ σ' τ' => permutes_comp_eq (hP u v σ τ) (hP v w σ' τ') (hP u w _ _),
    fun v w => (hU (v ⊗ w) (w ⊗ v) _ _ _ (braiding_permutes v w)).symm⟩

end OpenClosedWord.WordSanity

end
