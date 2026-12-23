/-
The motions of units, braiding and twist, read at the whole disc.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.WholeLaws

/-!
# Units, braiding and twist at the whole disc

With the value at the whole disc compared with the identity, growing a half disc is read as a
unitor, the half turn of the two halves as the braiding and the full turn as the twist.

## Main results

* `FactorizationHomology.Bridge.HalfPlane.ValComparison.unit_left_top`, `unit_right_top`: the
  unitors.
* `ValComparison.braid_top`: the braiding.
* `HalfPlane.twist_top`: the twist.
-/

open CategoryTheory MonoidalCategory Canon

noncomputable section

namespace FactorizationHomology.Bridge.HalfPlane

universe w v u

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {σ : DiscCocone k A A orientation} {ψ : σ.oneDisc whole ≅ 𝟭 A} {r : ℕ}

/-- A cast of the discs passes a forgetting. -/
theorem fold_unit {e e' : DiscEmbeddings orientation (r + 1)}
    {d : DiscEmbeddings orientation r} (he : e = e')
    (hd : d = (DiscConfiguration.drop r).precomp e)
    (hd' : d = (DiscConfiguration.drop r).precomp e') (X : Fin r → A)
    {Z : A} (f : σ.value.obj e' ((DiscTuple.addUnit A r).obj X) ⟶ Z) :
    (σ.value.cast hd rfl).hom ≫ (DiscValue.unitAt σ.unit e X).hom ≫
        (σ.value.cast he rfl).hom ≫ f =
      (σ.value.cast hd' rfl).hom ≫ (DiscValue.unitAt σ.unit e' X).hom ≫ f := by
  subst he hd
  simp [DiscValue.cast]
  exact congrArg (_ ≫ ·) (Category.id_comp f)

omit [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A] [Preadditive A] in
/-- Conjugating an equation along a composite. -/
theorem splice {Z₀ Z₁ D₀ D₁ E₀ E₁ F G : A} (μ : Z₀ ⟶ Z₁) (t₁ : Z₁ ⟶ D₁) (c₁ : D₁ ⟶ E₁)
    (r₁ : E₁ ⟶ G) (t₀ : Z₀ ⟶ D₀) (c₀ : D₀ ⟶ E₀) (M : E₀ ⟶ E₁) (r₀ : E₀ ⟶ F) (al : F ⟶ G)
    (h₁ : μ ≫ t₁ ≫ c₁ = t₀ ≫ c₀ ≫ M) (h₂ : M ≫ r₁ = r₀ ≫ al) :
    μ ≫ t₁ ≫ c₁ ≫ r₁ = (t₀ ≫ c₀ ≫ r₀) ≫ al := by
  simp only [Category.assoc]
  rw [reassoc_of% h₁, h₂]

/-- The full turn of the whole disc is the twist. -/
theorem twist_top (P : Path (Mor.id 1) (Mor.id 1))
    (hP : ∀ t, P t = Mor.ofConfig ((DiscMotion.fullTurn 0).config t)) (x : Fin 1 → A) :
    ((Val σ 1 1).map (X := ⟨Mor.id 1⟩) (Y := ⟨Mor.id 1⟩)
        (Path.Homotopic.Quotient.mk P)).app x 0 ≫ (idAt σ ψ 1).hom.app x 0 =
      (idAt σ ψ 1).hom.app x 0 ≫ (BalancedBraided.twist (x 0)).hom := by
  obtain ⟨a, T, rfl⟩ : ∃ a T, x = Fin.cons a T :=
    ⟨x 0, Fin.elim0, funext (Fin.cases rfl fun i => i.elim0)⟩
  have hm := mapIso_top (σ := σ) (ψ := ψ) (BalancedBraided.twist a) T
  rw [idAt_top]
  have key : ∀ {Z₀ Z₁ D D₀ E F G : A} (μ : Z₀ ⟶ Z₁) (t : Z₁ ⟶ D₀) (k : D₀ ⟶ D) (t₀ : Z₀ ⟶ D₀)
      (M : D ⟶ D) (u : D ⟶ E) (p : E ⟶ F) (th : F ⟶ G) (p' : E ⟶ G) (c : D₀ ⟶ E),
      μ ≫ t ≫ k = t₀ ≫ k ≫ M → c = k ≫ u → M ≫ u ≫ p' = u ≫ p ≫ th →
      μ ≫ t ≫ c ≫ p' = (t₀ ≫ c ≫ p) ≫ th := by
    intro Z₀ Z₁ D D₀ E F G μ t k t₀ M u p th p' c h₁ h₂ h₃
    subst h₂
    simp only [Category.assoc]
    rw [reassoc_of% h₁, h₃]
  have h := val_map_motion (DiscMotion.fullTurn 0) P hP isTotal_id isTotal_id
    (DiscMotion.fullTurn_zero whole) (DiscMotion.fullTurn_one whole) topDiscs_id topDiscs_id
    (Fin.cons a T) (σ := σ)
  rw [σ.turn_twist whole a T] at h
  exact key _ _ _ _ _ _ _ _ _ _ h (congrArg Iso.hom (σ.cast_trans _ _ _ _)).symm hm

namespace ValComparison

variable (V : ValComparison σ ψ)

/-- The unit put on the left and multiplied. -/
abbrev unitLeftMor : Mor 1 1 :=
  (dropMor 1).comp (pairMor 0)

/-- The unit put on the right and multiplied. -/
abbrev unitRightMor : Mor 1 1 :=
  (dropMor 1).comp braidRightMor

theorem isTotal_unitLeftMor : IsTotal unitLeftMor :=
  IsTotal.comp (fun _ => rfl) isTotal_pairMor

theorem isTotal_unitRightMor : IsTotal unitRightMor :=
  IsTotal.comp (fun _ => rfl) isTotal_braidRightMor

theorem topDiscs_unitLeftMor :
    topDiscs isTotal_unitLeftMor = (DiscConfiguration.drop 1).precomp wholeHalves :=
  (topDiscs_drop isTotal_pairMor _).trans (congrArg _ (topDiscs_ofConfig _))

theorem topDiscs_unitRightMor :
    topDiscs isTotal_unitRightMor = (DiscConfiguration.drop 1).precomp
      ((DiscConfiguration.relabel (swapFirst 0)).precomp wholeHalves) :=
  (topDiscs_drop isTotal_braidRightMor _).trans (congrArg _ topDiscs_braidRightMor)

/-- The reading of the unit put on the left. -/
def readUnitLeft : (Val σ 1 1).obj ⟨unitLeftMor⟩ ≅
    DiscTuple.addUnit A 1 ⋙ DiscTuple.merge A 0 :=
  V.readComp (dropAt σ ψ 1) (mergeAt σ ψ 0)

/-- The reading of the unit put on the right. -/
def readUnitRight : (Val σ 1 1).obj ⟨unitRightMor⟩ ≅
    DiscTuple.addUnit A 1 ⋙
      inertLabel _ (Mor.isInert_equiv (swapFirst 0)) ⋙ DiscTuple.merge A 0 :=
  V.readComp (dropAt σ ψ 1) V.readBraidRight

/-- The unit on the left, at the whole disc. -/
theorem readUnitLeft_top (x : Fin 1 → A) :
    (V.readUnitLeft.hom.app x 0 : _ ⟶ _) =
      (topIso σ isTotal_unitLeftMor x).hom ≫ (σ.value.cast topDiscs_unitLeftMor rfl).hom ≫
        (DiscValue.unitAt σ.unit wholeHalves x).hom ≫
        (DiscValue.fuseAt σ.fuse whole ((DiscTuple.addUnit A 1).obj x)).hom ≫
        (σ.value.cast rfl (eq_update_zero _)).hom ≫ ψ.hom.app _ := by
  have cross : ∀ (q : (Val σ 1 1).obj ⟨unitLeftMor⟩ ≅ DiscTuple.addUnit A 1 ⋙ DiscTuple.merge A 0)
      (q' : (Val σ 1 (0 + 1)).obj ⟨(dropMor 1).comp (pairMor 0)⟩ ≅
        DiscTuple.addUnit A 1 ⋙ DiscTuple.merge A 0),
      id q = q' → q.hom.app x 0 = q'.hom.app x 0 := fun q q' h => h ▸ rfl
  refine ((cross V.readUnitLeft (V.readComp (dropAt σ ψ 1) (mergeAt σ ψ 0)) rfl).trans
    (congrFun (V.readComp_dropAt (mergeAt σ ψ 0) x) 0)).trans ?_
  show (((dropIso σ 1).hom.app ⟨pairMor 0⟩).app x 0) ≫ _ = _
  rw [dropIso_top σ isTotal_pairMor isTotal_unitLeftMor x, mergeAt_top]
  refine (cancel_mid' _ _ _ (topIso σ isTotal_pairMor _) _).trans (congrArg (_ ≫ ·) ?_)
  exact fold_unit _ _ _ _ _

/-- The unit on the right, at the whole disc. -/
theorem readUnitRight_top (x : Fin 1 → A) :
    (V.readUnitRight.hom.app x 0 : _ ⟶ _) =
      (topIso σ isTotal_unitRightMor x).hom ≫ (σ.value.cast topDiscs_unitRightMor rfl).hom ≫
        (DiscValue.unitAt σ.unit ((DiscConfiguration.relabel (swapFirst 0)).precomp wholeHalves)
          x).hom ≫
        (σ.move (swapFirst 0) rfl (eq_inertLabel_comp (swapFirst 0) _ _)).hom ≫
        (DiscValue.fuseAt σ.fuse whole _).hom ≫
        (σ.value.cast rfl (eq_update_zero _)).hom ≫ ψ.hom.app _ := by
  refine (congrFun (V.readComp_dropAt V.readBraidRight x) 0).trans ?_
  show (((dropIso σ 1).hom.app ⟨braidRightMor⟩).app x 0) ≫ V.readBraidRight.hom.app _ 0 = _
  rw [dropIso_top σ isTotal_braidRightMor isTotal_unitRightMor, V.readBraidRight_top]
  refine (cancel_mid' _ _ _ (topIso σ isTotal_braidRightMor _) _).trans (congrArg (_ ≫ ·) ?_)
  exact fold_unit _ _ _ _ _

omit [BraidedCategory A] [BalancedBraided A] [Preadditive A] in
/-- The target of the reading of the unit put on the right. -/
theorem unitRight_label (x : Fin 1 → A) :
    x 0 ⊗ 𝟙_ A = (DiscTuple.addUnit A 1 ⋙
      inertLabel _ (Mor.isInert_equiv (swapFirst 0)) ⋙ DiscTuple.merge A 0).obj x 0 := by
  show _ = (DiscTuple.merge A 0).obj ((inertLabel _ _).obj ((DiscTuple.addUnit A 1).obj x)) 0
  rw [inertLabel_relabel]
  rfl

omit [BraidedCategory A] [BalancedBraided A] [Preadditive A] in
/-- The target of the reading of two exchanged and multiplied. -/
theorem braidRight_label (x : Fin 2 → A) :
    x 1 ⊗ x 0 = (inertLabel _ (Mor.isInert_equiv (swapFirst 0)) ⋙ DiscTuple.merge A 0).obj x 0 := by
  show _ = (DiscTuple.merge A 0).obj ((inertLabel _ _).obj x) 0
  rw [inertLabel_relabel]
  rfl

/-- The law of the left unit at the whole disc. -/
theorem unit_left_whole (a : A) (T : Fin 0 → A) :
    (σ.value.transportMotion (DiscMotion.grow 0 1 norm_one) whole
        (DiscMotion.grow_one_zero whole) (DiscMotion.grow_one 1 norm_one whole)
        (Fin.cons a T)).hom ≫
      (σ.value.cast rfl (eq_update_zero (Fin.cons a T))).hom ≫ ψ.hom.app a =
    ((DiscValue.unitAt σ.unit wholeHalves (Fin.cons a T)).hom ≫
      (DiscValue.fuseAt σ.fuse whole (Fin.cons (𝟙_ A) (Fin.cons a T))).hom ≫
      (σ.value.cast rfl (eq_update_zero (Fin.cons (𝟙_ A ⊗ a) T))).hom ≫
      ψ.hom.app (𝟙_ A ⊗ a)) ≫ (λ_ a).hom := by
  have law := congrArg Iso.hom (σ.fuse_unit_left whole a T)
  have hm := mapIso_top (σ := σ) (ψ := ψ) (λ_ a) T
  simp only [Iso.trans_hom] at law
  rw [← law]
  have key : ∀ {Z₀ Z₁ Z₂ Z₃ Z₄ W₁ W₂ W₃ : A} (u : Z₀ ⟶ Z₁) (f : Z₁ ⟶ Z₂) (μ : Z₂ ⟶ Z₃)
      (p : Z₃ ⟶ Z₄) (q : Z₄ ⟶ W₂) (c : Z₂ ⟶ W₁) (d : W₁ ⟶ W₃) (la : W₃ ⟶ W₂),
      μ ≫ p ≫ q = c ≫ d ≫ la → (u ≫ f ≫ μ) ≫ p ≫ q = (u ≫ f ≫ c ≫ d) ≫ la := by
    intro Z₀ Z₁ Z₂ Z₃ Z₄ W₁ W₂ W₃ u f μ p q c d la h
    simp only [Category.assoc]
    rw [h]
  exact key _ _ _ _ _ _ _ _ hm

/-- The law of the right unit at the whole disc. -/
theorem unit_right_whole (a : A) (T : Fin 0 → A) {z : Fin 2 → A}
    (hz : (DiscTuple.addUnit A 1).obj (Fin.cons a T) = z ∘ swapFirst 0)
    (hz₀ : a ⊗ 𝟙_ A = (DiscTuple.merge A 0).obj z 0) :
    (σ.value.transportMotion (DiscMotion.grow 0 (-1) (by simp)) whole
        (DiscMotion.grow_neg_one_zero whole) (DiscMotion.grow_one (-1) (by simp) whole)
        (Fin.cons a T)).hom ≫
      (σ.value.cast rfl (eq_update_zero (Fin.cons a T))).hom ≫ ψ.hom.app a =
    ((DiscValue.unitAt σ.unit ((DiscConfiguration.relabel (swapFirst 0)).precomp wholeHalves)
        (Fin.cons a T)).hom ≫
      (σ.move (swapFirst 0) rfl hz).hom ≫
      (DiscValue.fuseAt σ.fuse whole z).hom ≫
      (σ.value.cast rfl (eq_update_zero _)).hom ≫ ψ.hom.app _) ≫
        eqToHom hz₀.symm ≫ (ρ_ a).hom := by
  obtain rfl : z = Fin.cons a (Fin.cons (𝟙_ A) T) := funext fun i => by
    rw [show z i = (z ∘ swapFirst 0) ((swapFirst 0).symm i) by simp, ← hz]
    revert i
    exact Fin.cases rfl (Fin.cases rfl fun i => i.elim0)
  have law := congrArg Iso.hom (σ.fuse_unit_right whole a T)
  have hm := mapIso_top (σ := σ) (ψ := ψ) (ρ_ a) T
  simp only [Iso.trans_hom] at law
  rw [← law]
  have key : ∀ {Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ Z₆ W₁ W₂ W₃ : A} (u : Z₀ ⟶ Z₁) (c₁ : Z₁ ⟶ Z₂) (r : Z₂ ⟶ Z₃)
      (f : Z₃ ⟶ Z₄) (μ : Z₄ ⟶ Z₅) (p : Z₅ ⟶ Z₆) (q : Z₆ ⟶ W₂) (c : Z₄ ⟶ W₁) (d : W₁ ⟶ W₃)
      (e : W₃ ⟶ W₃) (la : W₃ ⟶ W₂) (m : Z₁ ⟶ Z₃),
      μ ≫ p ≫ q = c ≫ d ≫ la → m = c₁ ≫ r → e = 𝟙 W₃ →
        (u ≫ c₁ ≫ r ≫ f ≫ μ) ≫ p ≫ q = (u ≫ m ≫ f ≫ c ≫ d) ≫ e ≫ la := by
    intro Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ Z₆ W₁ W₂ W₃ u c₁ r f μ p q c d e la m h h' h''
    subst h' h''
    simp only [Category.assoc, Category.id_comp]
    rw [h]
  exact key _ _ _ _ _ _ _ _ _ _ _ _ hm rfl rfl

/-- The law of the braiding at the whole disc. -/
theorem braid_whole (a b : A) (T : Fin 0 → A) {z : Fin 2 → A}
    (hz : (Fin.cons a (Fin.cons b T) : Fin 2 → A) = z ∘ swapFirst 0)
    (hz₀ : b ⊗ a = (DiscTuple.merge A 0).obj z 0) :
    (σ.value.transportMotion (DiscMotion.halfTurn 0) whole (DiscMotion.halfTurn_zero whole)
        (DiscMotion.halfTurn_one whole) (Fin.cons a (Fin.cons b T))).hom ≫
      (σ.move (swapFirst 0) rfl hz).hom ≫
      (DiscValue.fuseAt σ.fuse whole z).hom ≫
      (σ.value.cast rfl (eq_update_zero _)).hom ≫ ψ.hom.app _ =
    ((DiscValue.fuseAt σ.fuse whole (Fin.cons a (Fin.cons b T))).hom ≫
      (σ.value.cast rfl (eq_update_zero (Fin.cons (a ⊗ b) T))).hom ≫
      ψ.hom.app (a ⊗ b)) ≫ (β_ a b).hom ≫ eqToHom hz₀ := by
  obtain rfl : z = Fin.cons b (Fin.cons a T) := funext fun i => by
    rw [show z i = (z ∘ swapFirst 0) ((swapFirst 0).symm i) by simp, ← hz]
    revert i
    exact Fin.cases rfl (Fin.cases rfl fun i => i.elim0)
  have law := congrArg Iso.hom (σ.fuse_braiding whole a b T)
  have hm := mapIso_top (σ := σ) (ψ := ψ) (β_ a b) T
  simp only [Iso.trans_hom] at law
  have key : ∀ {Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ Z₆ W₁ W₂ W₃ : A} (t : Z₀ ⟶ Z₁) (c₁ : Z₁ ⟶ Z₂) (r : Z₂ ⟶ Z₃)
      (f : Z₃ ⟶ Z₄) (g : Z₀ ⟶ W₁) (μ : W₁ ⟶ Z₄) (p : Z₄ ⟶ Z₅) (q : Z₅ ⟶ Z₆) (c : W₁ ⟶ W₂)
      (d : W₂ ⟶ W₃) (la : W₃ ⟶ Z₆) (e : Z₆ ⟶ Z₆) (m : Z₁ ⟶ Z₃),
      g ≫ μ = t ≫ c₁ ≫ r ≫ f → μ ≫ p ≫ q = c ≫ d ≫ la → m = c₁ ≫ r → e = 𝟙 Z₆ →
        t ≫ m ≫ f ≫ p ≫ q = (g ≫ c ≫ d) ≫ la ≫ e := by
    intro Z₀ Z₁ Z₂ Z₃ Z₄ Z₅ Z₆ W₁ W₂ W₃ t c₁ r f g μ p q c d la e m h₁ h₂ h₃ h₄
    subst h₃ h₄
    simp only [Category.assoc, Category.comp_id]
    rw [← reassoc_of% h₁, h₂]
  exact key _ _ _ _ _ _ _ _ _ _ _ _ _ law hm rfl rfl

/-- Growing the right half disc is the left unitor. -/
theorem unit_left_top (P : Path unitLeftMor (Mor.id 1))
    (hP : ∀ t, P t = Mor.ofConfig ((DiscMotion.grow 0 1 norm_one).config t)) (x : Fin 1 → A) :
    ((Val σ 1 1).map (X := ⟨unitLeftMor⟩) (Y := ⟨Mor.id 1⟩)
        (Path.Homotopic.Quotient.mk P)).app x 0 ≫ (idAt σ ψ 1).hom.app x 0 =
      V.readUnitLeft.hom.app x 0 ≫ (λ_ (x 0)).hom := by
  obtain ⟨a, T, rfl⟩ : ∃ a T, x = Fin.cons a T :=
    ⟨x 0, Fin.elim0, funext (Fin.cases rfl fun i => i.elim0)⟩
  have hc : (σ.value.cast topDiscs_id (eq_update_zero (Fin.cons a T))).hom =
      (σ.value.cast topDiscs_id rfl).hom ≫
        (σ.value.cast rfl (eq_update_zero (Fin.cons a T))).hom :=
    (congrArg Iso.hom (σ.cast_trans _ _ _ _)).symm
  rw [idAt_top, hc, V.readUnitLeft_top]
  refine (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.assoc _ _ _))).trans ?_
  exact splice _ _ _ _ _ _ _ _ _ (val_map_motion (DiscMotion.grow 0 1 norm_one) P hP
    isTotal_unitLeftMor isTotal_id (DiscMotion.grow_one_zero whole)
    (DiscMotion.grow_one 1 norm_one whole) topDiscs_unitLeftMor topDiscs_id (Fin.cons a T))
    (unit_left_whole a T)

/-- Growing the left half disc is the right unitor. -/
theorem unit_right_top (P : Path unitRightMor (Mor.id 1))
    (hP : ∀ t, P t = Mor.ofConfig ((DiscMotion.grow 0 (-1) (by simp)).config t))
    (x : Fin 1 → A) :
    ((Val σ 1 1).map (X := ⟨unitRightMor⟩) (Y := ⟨Mor.id 1⟩)
        (Path.Homotopic.Quotient.mk P)).app x 0 ≫ (idAt σ ψ 1).hom.app x 0 =
      V.readUnitRight.hom.app x 0 ≫ eqToHom (unitRight_label x).symm ≫ (ρ_ (x 0)).hom := by
  obtain ⟨a, T, rfl⟩ : ∃ a T, x = Fin.cons a T :=
    ⟨x 0, Fin.elim0, funext (Fin.cases rfl fun i => i.elim0)⟩
  have hc : (σ.value.cast topDiscs_id (eq_update_zero (Fin.cons a T))).hom =
      (σ.value.cast topDiscs_id rfl).hom ≫
        (σ.value.cast rfl (eq_update_zero (Fin.cons a T))).hom :=
    (congrArg Iso.hom (σ.cast_trans _ _ _ _)).symm
  rw [idAt_top, hc, V.readUnitRight_top]
  refine (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.assoc _ _ _))).trans ?_
  exact splice _ _ _ _ _ _ _ _ _ (val_map_motion (DiscMotion.grow 0 (-1) (by simp)) P hP
    isTotal_unitRightMor isTotal_id (DiscMotion.grow_neg_one_zero whole)
    (DiscMotion.grow_one (-1) (by simp) whole) topDiscs_unitRightMor topDiscs_id (Fin.cons a T))
    (unit_right_whole a T _ (unitRight_label (Fin.cons a T)))

/-- The half turn of the two halves is the braiding. -/
theorem braid_top (P : Path (pairMor 0) braidRightMor)
    (hP : ∀ t, P t = Mor.ofConfig ((DiscMotion.halfTurn 0).config t)) (x : Fin 2 → A) :
    ((Val σ 2 1).map (X := ⟨pairMor 0⟩) (Y := ⟨braidRightMor⟩)
        (Path.Homotopic.Quotient.mk P)).app x 0 ≫ V.readBraidRight.hom.app x 0 =
      (mergeAt σ ψ 0).hom.app x 0 ≫ (β_ (x 0) (x 1)).hom ≫ eqToHom (braidRight_label x) := by
  obtain ⟨a, b, T, rfl⟩ : ∃ a b T, x = Fin.cons a (Fin.cons b T) :=
    ⟨x 0, x 1, Fin.elim0, funext (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))⟩
  rw [V.readBraidRight_top, mergeAt_top]
  exact splice _ _ _ _ _ _ _ _ _ (val_map_motion (DiscMotion.halfTurn 0) P hP isTotal_pairMor
    isTotal_braidRightMor (DiscMotion.halfTurn_zero whole) (DiscMotion.halfTurn_one whole)
    (topDiscs_ofConfig _) topDiscs_braidRightMor _)
    (braid_whole a b T _ (braidRight_label (Fin.cons a (Fin.cons b T))))

end ValComparison

end FactorizationHomology.Bridge.HalfPlane

end
