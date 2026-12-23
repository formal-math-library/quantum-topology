/-
A family in the right half beside a whole left half.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.Comparison
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.BehindOperations

/-!
# A family beside a disc

A cocone on the half plane which is the identity at the whole disc values the two halves at the
tensor product; with a family in the right half it is the label of the left half tensor the value
of the family, naturally and compatibly with the operations on the family.

## Main definitions

* `FactorizationHomology.Bridge.HalfPlane.besideHom`: the comparison.
* `HalfPlane.besideIso`: it, with the left half numbered first.

## Main results

* `HalfPlane.besideIso_natural`, `besideIso_transport`, `besideIso_move`, `besideIso_fuse`,
  `besideIso_unit`: it respects maps of labels, isotopies and the operations on the family.
-/

open CategoryTheory Limits MonoidalCategory Canon

noncomputable section

namespace FactorizationHomology.Bridge.HalfPlane

universe w v u uE

section Transformations

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {E : Type uE} [Category.{v} E] [Preadditive E] [Linear k E]

/-- Composition of transformations. -/
def composed {ρ ρ' ρ'' : DiscCocone k A E orientation} (t : ρ.Transformation ρ')
    (t' : ρ'.Transformation ρ'') : ρ.Transformation ρ'' :=
  CategoryStruct.comp (obj := DiscCoconeCat k A E orientation) (X := ⟨ρ⟩) (Y := ⟨ρ'⟩) (Z := ⟨ρ''⟩)
    t t'

/-- A transformation of functors after a cocone. -/
def postcompMap (σ : DiscCocone k A E orientation) {Φ Φ' : E ⥤ E} [Φ.Additive] [Φ.Linear k]
    [PreservesColimitsOfSize.{v, v} Φ] [Φ'.Additive] [Φ'.Linear k]
    [PreservesColimitsOfSize.{v, v} Φ'] (η : Φ ⟶ Φ') :
    (σ.postcomp Φ).Transformation (σ.postcomp Φ') where
  app r := Functor.whiskerLeft (σ.value r) ((Functor.whiskeringRight _ _ _).map η)
  relabel_comm τ := by ext e X; exact η.naturality _
  fuse_comm r := by ext e X; exact η.naturality _
  unit_comm r := by ext e X; exact η.naturality _

end Transformations

/-- The two halves. -/
def halves : DiscEmbeddings orientation 2 :=
  (DiscConfiguration.pair 0).precomp whole

/-- The two halves, the right one first. -/
def halvesBack : DiscEmbeddings orientation 2 :=
  (DiscConfiguration.relabel (swapFirst 0)).precomp halves

/-- The bystander before the front. -/
def slotFirstFun (m : ℕ) : Fin (m + 1) → Fin (1 + m) :=
  Fin.cons (back 0) fun j => front j

/-- It lists every place once. -/
theorem bijective_slotFirstFun (m : ℕ) : Function.Bijective (slotFirstFun m) := by
  rw [Fintype.bijective_iff_surjective_and_card]
  exact ⟨forall_append (P := fun p => ∃ q, slotFirstFun m q = p) (fun i => ⟨i.succ, rfl⟩)
    fun j => ⟨0, congrArg back (Subsingleton.elim 0 j)⟩, by simp; omega⟩

/-- The bystander numbered first. -/
def slotFirst (m : ℕ) : Fin (m + 1) ≃ Fin (1 + m) :=
  Equiv.ofBijective _ (bijective_slotFirstFun m)

/-- The left half whole and a family in the right one. -/
def rightHalf (m : ℕ) : C(Emb (Fin m), Emb (Fin (m + 1))) :=
  (numbered (slotFirst m)).comp (trailMap halvesBack m)

variable {A : Type u} [Category.{v} A] [MonoidalCategory A]

omit [Category.{v} A] [MonoidalCategory A] in
/-- Labels with that of the left half first. -/
theorem append_eq_comp_slotFirst {m : ℕ} (X : Fin 1 → A) (Y : Fin m → A) :
    (append X Y : Fin (m + 1) → A) = append Y (fun _ : Fin 1 => X 0) ∘ slotFirst m :=
  funext (Fin.cases (append_back Y (fun _ : Fin 1 => X 0) 0).symm
    fun j => (append_front Y (fun _ : Fin 1 => X 0) j).symm)

/-- The labels of one disc. -/
abbrev unitTuple (y : A) : Fin 1 → A :=
  (DiscTuple.update (fun _ : Fin 1 => 𝟙_ A) 0).obj y

/-- The label of one disc. -/
theorem unitTuple_zero (y : A) : unitTuple y 0 = y := by
  simp [unitTuple, DiscTuple.update]

/-- Labels of one disc are known from the first. -/
theorem eq_unitTuple (X : Fin 1 → A) : X = unitTuple (X 0) :=
  funext fun i => by rw [Fin.fin_one_eq_zero i, unitTuple_zero]

variable {k : Type w} [CommRing k] [BraidedCategory A] [BalancedBraided A] [Preadditive A]
  [Linear k A] (σ : DiscCocone k A A orientation) (ψ : σ.oneDisc whole ≅ 𝟭 A)

/-- The value at the whole disc is the label. -/
def wholeIso (X : Fin 1 → A) : σ.value.obj whole X ≅ X 0 :=
  σ.value.cast rfl (eq_unitTuple X) ≪≫ ψ.app (X 0)

/-- It is natural. -/
theorem wholeIso_natural {X X' : Fin 1 → A} (f : X ⟶ X') :
    ((σ.value 1).obj ⟨whole⟩).map f ≫ (wholeIso σ ψ X').hom = (wholeIso σ ψ X).hom ≫ f 0 := by
  have hf : f ≫ eqToHom (eq_unitTuple X') =
      eqToHom (eq_unitTuple X) ≫ (DiscTuple.update (fun _ : Fin 1 => 𝟙_ A) 0).map (f 0) := by
    funext i
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    show f 0 ≫ eqToHom (eq_unitTuple X') 0 =
      eqToHom (eq_unitTuple X) 0 ≫ (DiscTuple.update (fun _ : Fin 1 => 𝟙_ A) 0).map (f 0) 0
    simp [DiscTuple.update, Functor.eqToHom_proj]
    have key : ∀ {a b c b' : A} (g : a ⟶ b) (p : b = c) (q : a = b') (r : b' = a) (t : b = c),
        g ≫ eqToHom p = eqToHom q ≫ eqToHom r ≫ g ≫ eqToHom t := fun g p q r t => by
      subst p q
      simp
    exact key _ _ _ _ _
  have hn := ψ.hom.naturality (f 0)
  have key : ∀ {W W' : A} (F : (Fin 1 → A) ⥤ A) {U U' : Fin 1 → A} (p : X = U) (q : X' = U')
      (g : U ⟶ U') (_ : f ≫ eqToHom q = eqToHom p ≫ g) (a : F.obj U ⟶ W) (b : F.obj U' ⟶ W')
      (f₀ : W ⟶ W'), F.map g ≫ b = a ≫ f₀ →
      F.map f ≫ eqToHom (congrArg F.obj q) ≫ b = (eqToHom (congrArg F.obj p) ≫ a) ≫ f₀ := by
    intro W W' F U U' p q g hg a b f₀ h
    subst p q
    obtain rfl : f = g := by simpa using hg
    simpa using h
  exact key _ _ _ _ hf _ _ _ hn

/-- The value at the two halves is the product of their labels. -/
def halvesIso (Z : Fin 2 → A) : σ.value.obj halves Z ≅ Z 0 ⊗ Z (Fin.succ 0) :=
  DiscValue.fuseAt σ.fuse whole Z ≪≫ wholeIso σ ψ _

/-- It is natural. -/
theorem halvesIso_natural {Z Z' : Fin 2 → A} (f : Z ⟶ Z') :
    ((σ.value 2).obj ⟨halves⟩).map f ≫ (halvesIso σ ψ Z').hom =
      (halvesIso σ ψ Z).hom ≫ (f 0 ⊗ₘ f (Fin.succ 0)) := by
  have h₁ := ((σ.fuse 0).hom.app ⟨whole⟩).naturality f
  have h₂ := wholeIso_natural σ ψ ((DiscTuple.merge A 0).map f)
  have key : ∀ {a b a' b' c c' : A} (m : a ⟶ b) (p : b ⟶ b') (q : b' ⟶ c') (p' : a ⟶ a')
      (m' : a' ⟶ b') (q' : a' ⟶ c) (m'' : c ⟶ c'),
      m ≫ p = p' ≫ m' → m' ≫ q = q' ≫ m'' → m ≫ p ≫ q = (p' ≫ q') ≫ m'' :=
    fun m p q p' m' q' m'' h₁ h₂ => by rw [reassoc_of% h₁, h₂, Category.assoc]
  exact key _ _ _ _ _ _ _ h₁ h₂

/-- The value at the two halves, the right one first. -/
def halvesBackIso (Z : Fin 2 → A) : σ.value.obj halvesBack Z ≅ Z (Fin.succ 0) ⊗ Z 0 :=
  σ.move (swapFirst 0) rfl (funext (Fin.cases rfl (Fin.cases rfl fun i => i.elim0)) :
      Z = (Z ∘ swapFirst 0) ∘ swapFirst 0) ≪≫ halvesIso σ ψ (Z ∘ swapFirst 0)

/-- It is natural. -/
theorem halvesBackIso_natural {Z Z' : Fin 2 → A} (f : Z ⟶ Z') :
    ((σ.value 2).obj ⟨halvesBack⟩).map f ≫ (halvesBackIso σ ψ Z').hom =
      (halvesBackIso σ ψ Z).hom ≫ (f (Fin.succ 0) ⊗ₘ f 0) := by
  have h₁ := σ.move_natural (swapFirst 0) (rfl : halvesBack = _) (X := Z ∘ swapFirst 0) (X' := Z)
    (funext (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))) (Y := Z' ∘ swapFirst 0) (Y' := Z')
    (funext (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))) (fun i => f (swapFirst 0 i)) f
    (Fin.cases ((Category.comp_id _).trans (Category.id_comp _).symm)
      (Fin.cases ((Category.comp_id _).trans (Category.id_comp _).symm) fun i => i.elim0))
  have h₂ := halvesIso_natural σ ψ (Z := Z ∘ swapFirst 0) (Z' := Z' ∘ swapFirst 0)
    (fun i => f (swapFirst 0 i))
  have key : ∀ {a b a' b' c c' : A} (m : a ⟶ b) (p : b ⟶ b') (q : b' ⟶ c') (p' : a ⟶ a')
      (m' : a' ⟶ b') (q' : a' ⟶ c) (m'' : c ⟶ c'),
      m ≫ p = p' ≫ m' → m' ≫ q = q' ≫ m'' → m ≫ p ≫ q = (p' ≫ q') ≫ m'' :=
    fun m p q p' m' q' m'' h₁ h₂ => by rw [reassoc_of% h₁, h₂, Category.assoc]
  exact key _ _ _ _ _ _ _ h₁ h₂

variable [MonoidalPreadditive A] [MonoidalLinear k A]
  [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorLeft X)]

/-- The labels in front of that of the left half. -/
abbrev besideLabels (x : A) {r : ℕ} (X : Fin r → A) : Fin (1 + r) → A :=
  append X fun _ : Fin 1 => x

/-- At the whole disc, a family beside a disc is the tensor product. -/
def besideWhole (x : A) : (trail σ halvesBack fun _ : Fin 1 => x).oneDisc whole ≅
    (σ.postcomp (tensorLeft x)).oneDisc whole :=
  NatIso.ofComponents
    (fun y => σ.value.cast (appendEmb_whole halvesBack) rfl ≪≫
      halvesBackIso σ ψ (besideLabels x (unitTuple y)) ≪≫
        whiskerLeftIso x (eqToIso (unitTuple_zero y) ≪≫ (ψ.app y).symm))
    fun {y y'} f => by
      have h₀ : (DiscTuple.update (fun _ : Fin 1 => 𝟙_ A) 0).map f 0 ≫
          eqToHom (unitTuple_zero y') = eqToHom (unitTuple_zero y) ≫ f := by
        simp [DiscTuple.update]
        exact congrArg (eqToHom _ ≫ ·) ((congrArg (f ≫ ·) (eqToHom_trans _ _)).trans
          (Category.comp_id f))
      have h₁ := halvesBackIso_natural σ ψ (Z := besideLabels x (unitTuple y))
        (Z' := besideLabels x (unitTuple y'))
        (appendMap ((DiscTuple.update (fun _ : Fin 1 => 𝟙_ A) 0).map f) (𝟙 _))
      have key : ∀ {a a' b b' c c' d d' e e' : A} (m : a ⟶ a') (p : a ≅ b) (p' : a' ≅ b')
          (n : b ⟶ b') (u : b ≅ x ⊗ c) (u' : b' ≅ x ⊗ c') (g : c ⟶ c') (q : c ≅ d) (q' : c' ≅ d')
          (h : d ⟶ d') (t : e ≅ d) (t' : e' ≅ d') (l : e ⟶ e'),
          m ≫ p'.hom = p.hom ≫ n → n ≫ u'.hom = u.hom ≫ (𝟙 x ⊗ₘ g) →
          g ≫ q'.hom = q.hom ≫ h → l ≫ t'.hom = t.hom ≫ h →
          m ≫ (p' ≪≫ u' ≪≫ whiskerLeftIso x (q' ≪≫ t'.symm)).hom =
            (p ≪≫ u ≪≫ whiskerLeftIso x (q ≪≫ t.symm)).hom ≫ x ◁ l := by
        intro a a' b b' c c' d d' e e' m p p' n u u' g q q' h t t' l hm hn hg hl
        have hl' : t.inv ≫ l = h ≫ t'.inv := by
          rw [Iso.eq_comp_inv, Category.assoc, hl, Iso.inv_hom_id_assoc]
        simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc]
        rw [reassoc_of% hm, reassoc_of% hn, id_tensorHom]
        simp only [← MonoidalCategory.whiskerLeft_comp, Category.assoc]
        rw [reassoc_of% hg, hl']
      have hc : ∀ {e e' : DiscEmbeddings orientation 2} (h : e = e') {Z Z' : Fin 2 → A}
          (g : Z ⟶ Z'), ((σ.value 2).obj ⟨e⟩).map g ≫ (σ.value.cast h (rfl : Z' = Z')).hom =
            (σ.value.cast h (rfl : Z = Z)).hom ≫ ((σ.value 2).obj ⟨e'⟩).map g := by
        rintro e _ rfl Z Z' g
        exact (Category.comp_id _).trans (Category.id_comp _).symm
      exact key _ _ _ _ _ _ _ _ _ _ _ _ _ (hc (appendEmb_whole halvesBack) _) h₁ h₀
        (ψ.hom.naturality f)

/-- A family in the right half is beside the left one. -/
def besideHom (x : A) :
    (trail σ halvesBack fun _ : Fin 1 => x).Hom (σ.postcomp (tensorLeft x)) :=
  homOfWhole (besideWhole σ ψ x)

/-- The comparison at a family, as an isomorphism. -/
def besideAt (x : A) {m : ℕ} (f : Emb (Fin m)) (Y : Fin m → A) :
    σ.value.obj (trailMap halvesBack m f) (besideLabels x Y) ≅ x ⊗ σ.value.obj f Y :=
  (((besideHom σ ψ x).iso m).app ⟨f⟩).app Y

/-- The comparison, the left half numbered first. -/
def besideIso (X : Fin 1 → A) {m : ℕ} (f : Emb (Fin m)) (Y : Fin m → A) :
    σ.value.obj (rightHalf m f) (append X Y) ≅ X 0 ⊗ σ.value.obj f Y :=
  renumber σ (slotFirst m) rfl (append_eq_comp_slotFirst X Y) ≪≫ besideAt σ ψ (X 0) f Y

/-- At the whole disc the comparison is natural in the label of the left half. -/
theorem besideWhole_natural {x x' : A} (h : x ⟶ x') :
    (trailLabels σ (e := halvesBack) (Y := fun _ : Fin 1 => x) (Z := fun _ : Fin 1 => x')
        fun _ => h).atOneDisc whole ≫ (besideWhole σ ψ x').hom =
      (besideWhole σ ψ x).hom ≫ (postcompMap σ ((curriedTensor A).map h)).atOneDisc whole := by
  ext y
  have key : ∀ {a a' b b' c : A} (m : a ⟶ a') (p : a ≅ b) (p' : a' ≅ b') (n : b ⟶ b')
      (u : b ≅ x ⊗ c) (u' : b' ≅ x' ⊗ c) {e : A} (q : c ≅ e),
      m ≫ p'.hom = p.hom ≫ n → n ≫ u'.hom = u.hom ≫ (h ⊗ₘ 𝟙 c) →
      m ≫ (p' ≪≫ u' ≪≫ whiskerLeftIso x' q).hom =
        (p ≪≫ u ≪≫ whiskerLeftIso x q).hom ≫ h ▷ e := by
    intro a a' b b' c m p p' n u u' e q hm hn
    simp only [Iso.trans_hom, whiskerLeftIso_hom, Category.assoc]
    rw [reassoc_of% hm, reassoc_of% hn, tensorHom_id, whisker_exchange]
  have hc : ∀ {e e' : DiscEmbeddings orientation 2} (h : e = e') {Z Z' : Fin 2 → A}
      (g : Z ⟶ Z'), ((σ.value 2).obj ⟨e⟩).map g ≫ (σ.value.cast h (rfl : Z' = Z')).hom =
        (σ.value.cast h (rfl : Z = Z)).hom ≫ ((σ.value 2).obj ⟨e'⟩).map g := by
    rintro e _ rfl Z Z' g
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  exact key _ _ _ _ _ _ _ (hc (appendEmb_whole halvesBack) _)
    (halvesBackIso_natural σ ψ (Z := besideLabels x (unitTuple y))
      (Z' := besideLabels x' (unitTuple y)) (appendMap (𝟙 (unitTuple y)) fun _ => h))

/-- The comparison is natural in the label of the left half. -/
theorem besideAt_natural_left {x x' : A} (h : x ⟶ x') {m : ℕ} (f : Emb (Fin m))
    (Y : Fin m → A) :
    ((σ.value _).obj ⟨trailMap halvesBack m f⟩).map (appendMap (𝟙 Y) fun _ : Fin 1 => h) ≫
        (besideAt σ ψ x' f Y).hom = (besideAt σ ψ x f Y).hom ≫ h ▷ σ.value.obj f Y := by
  have e : composed (trailLabels σ (e := halvesBack) (Y := fun _ : Fin 1 => x)
      (Z := fun _ : Fin 1 => x') fun _ => h) (besideHom σ ψ x').toTransformation =
    composed (besideHom σ ψ x).toTransformation (postcompMap σ ((curriedTensor A).map h)) :=
    transformation_ext ((congrArg (_ ≫ ·) (homOfWhole_atOneDisc _)).trans
      ((besideWhole_natural σ ψ h).trans (congrArg (· ≫ _) (homOfWhole_atOneDisc _)).symm))
  exact congr_app (congr_app (congrArg (fun t => DiscCocone.Transformation.app t m) e) ⟨f⟩) Y

/-- The comparison is natural in the labels of the family. -/
theorem besideAt_natural (x : A) {m : ℕ} (f : Emb (Fin m)) {Y Y' : Fin m → A} (g : Y ⟶ Y') :
    ((σ.value _).obj ⟨trailMap halvesBack m f⟩).map (appendMap g (𝟙 fun _ : Fin 1 => x)) ≫
        (besideAt σ ψ x f Y').hom = (besideAt σ ψ x f Y).hom ≫ x ◁ ((σ.value m).obj ⟨f⟩).map g :=
  (((besideHom σ ψ x).iso m).hom.app ⟨f⟩).naturality g

/-- The comparison, the left half first, is natural in all labels. -/
theorem besideIso_natural {X X' : Fin 1 → A} (φ : X ⟶ X') {m : ℕ} (f : Emb (Fin m))
    {Y Y' : Fin m → A} (g : Y ⟶ Y') :
    ((σ.value _).obj ⟨rightHalf m f⟩).map (appendMap φ g) ≫ (besideIso σ ψ X' f Y').hom =
      (besideIso σ ψ X f Y).hom ≫ (φ 0 ⊗ₘ ((σ.value m).obj ⟨f⟩).map g) := by
  have hg : appendMap g (fun _ : Fin 1 => φ 0) =
      appendMap g (𝟙 fun _ : Fin 1 => X 0) ≫ appendMap (𝟙 Y') fun _ : Fin 1 => φ 0 := by
    rw [← appendMap_comp, Category.comp_id, Category.id_comp]
  have h₀ := renumber_natural σ (slotFirst m) (rfl : rightHalf m f = _)
    (append_eq_comp_slotFirst X Y) (append_eq_comp_slotFirst X' Y')
    (appendMap g fun _ : Fin 1 => φ 0) (appendMap φ g) (Fin.cases (by
      have key : ∀ {a b c d : A} (p : a ⟶ b) (q : b = c) (r : a = d) (s : d ⟶ c),
          s = eqToHom r.symm ≫ p ≫ eqToHom q → p ≫ eqToHom q = eqToHom r ≫ s :=
        fun p q r s h => by simp [h]
      refine key _ _ _ _ ?_
      exact (comp_eqToHom_iff _ _ _).1 (appendMap_back g (fun _ : Fin 1 => φ 0) 0) |>.trans
        (Category.assoc _ _ _))
      fun j => by
      have key : ∀ {a b c d : A} (p : a ⟶ b) (q : b = c) (r : a = d) (s : d ⟶ c),
          s = eqToHom r.symm ≫ p ≫ eqToHom q → p ≫ eqToHom q = eqToHom r ≫ s :=
        fun p q r s h => by simp [h]
      refine key _ _ _ _ ?_
      exact (comp_eqToHom_iff _ _ _).1 (appendMap_front g (fun _ : Fin 1 => φ 0) j) |>.trans
        (Category.assoc _ _ _))
  rw [besideIso, besideIso, Iso.trans_hom, Iso.trans_hom, reassoc_of% h₀, hg, Functor.map_comp,
    Category.assoc, Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  refine (congrArg (_ ≫ ·) (besideAt_natural_left σ ψ (φ 0) f Y')).trans ?_
  exact ((reassoc_of% besideAt_natural σ ψ (X 0) f g) (φ 0 ▷ _)).trans
    (congrArg (_ ≫ ·) (tensorHom_def' _ _).symm)

/-- The comparison follows isotopies of the family. -/
theorem besideIso_transport (X : Fin 1 → A) {m : ℕ} {f f' : Emb (Fin m)} (p : Path f f')
    (Y : Fin m → A) :
    σ.value.transport (p.map (rightHalf m).continuous) (append X Y) ≪≫ besideIso σ ψ X f' Y =
      besideIso σ ψ X f Y ≪≫ whiskerLeftIso (X 0) (σ.value.transport p Y) := by
  have h₁ := renumber_transport σ (slotFirst m) (p.map (trailMap halvesBack m).continuous)
    (p.map (rightHalf m).continuous) (fun t => rfl) rfl rfl (append_eq_comp_slotFirst X Y)
  have h₂ := congr_app (((besideHom σ ψ (X 0)).iso m).hom.naturality
    (X := ⟨f⟩) (Y := ⟨f'⟩) (Path.Homotopic.Quotient.mk p)) Y
  exact (Iso.trans_assoc _ _ _).symm.trans ((congrArg (· ≪≫ _) h₁).trans
    ((Iso.trans_assoc _ _ _).trans ((congrArg (_ ≪≫ ·) (Iso.ext h₂)).trans
      (Iso.trans_assoc _ _ _).symm)))

/-- The comparison follows renumberings of the family. -/
theorem besideIso_move (X : Fin 1 → A) {m : ℕ} (τ : Equiv.Perm (Fin m)) {f f' : Emb (Fin m)}
    {Y Y' : Fin m → A} (hf : f' = (DiscConfiguration.relabel τ).precomp f) (hY : Y' = Y ∘ τ)
    (he : rightHalf m f' = (DiscConfiguration.relabel (fixFirst τ)).precomp (rightHalf m f))
    (hX : (append X Y' : Fin (m + 1) → A) = append X Y ∘ fixFirst τ) :
    σ.move (fixFirst τ) he hX ≪≫ besideIso σ ψ X f Y =
      besideIso σ ψ X f' Y' ≪≫ whiskerLeftIso (X 0) (σ.move τ hf hY) := by
  subst hf hY
  have hs : (fixFirst τ).trans (slotFirst m) = (slotFirst m).trans (appendPerm τ) :=
    Equiv.ext (Fin.cases (appendPerm_back τ (0 : Fin 1)).symm
      fun j => (appendPerm_front τ j).symm)
  have h₀ : σ.move (fixFirst τ) he hX ≪≫
      renumber σ (slotFirst m) rfl (append_eq_comp_slotFirst X Y) =
        renumber σ (slotFirst m) rfl (append_eq_comp_slotFirst X (Y ∘ τ)) ≪≫
          trailRelabelAt σ halvesBack (fun _ : Fin 1 => X 0) τ f Y := by
    have key : ∀ {a b c d : ℕ} {α : Fin a ≃ Fin b} {β : Fin b ≃ Fin d} {γ : Fin a ≃ Fin c}
        {δ : Fin c ≃ Fin d} (_ : α.trans β = γ.trans δ) {e : Emb (Fin d)} {u : Emb (Fin b)}
        {w : Emb (Fin c)} {z : Emb (Fin a)} {U : Fin d → A} {V : Fin b → A} {W : Fin c → A}
        {Z : Fin a → A} (hu : u = Emb.select β β.injective e) (hV : V = U ∘ β)
        (hz : z = Emb.select α α.injective u) (hZ : Z = V ∘ α)
        (hw : w = Emb.select δ δ.injective e) (hW : W = U ∘ δ)
        (hz' : z = Emb.select γ γ.injective w) (hZ' : Z = W ∘ γ),
        renumber σ α hz hZ ≪≫ renumber σ β hu hV = renumber σ γ hz' hZ' ≪≫ renumber σ δ hw hW := by
      intros
      rw [renumber_trans, renumber_trans]
      exact renumber_congr σ (by assumption) _ _
    exact key hs _ _ (he.trans (relabel_precomp_eq_select _ _)) hX
      ((appendEmb_relabel τ halvesBack f).trans (relabel_precomp_eq_select _ _)) _ _ _
  have h₂ := congr_app (congr_app ((besideHom σ ψ (X 0)).relabel_comm τ) ⟨f⟩) Y
  exact (Iso.trans_assoc _ _ _).symm.trans ((congrArg (· ≪≫ _) h₀).trans
    ((Iso.trans_assoc _ _ _).trans ((congrArg (_ ≪≫ ·) (Iso.ext
      (h₂.trans (congrArg (_ ≫ ·) (congrArg (X 0 ◁ ·) (Category.id_comp _).symm))))).trans
        (Iso.trans_assoc _ _ _).symm)))

omit [MonoidalPreadditive A] [MonoidalLinear k A]
  [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorLeft X)] in
/-- Renumberings pass a splitting, at sums of any form. -/
theorem renumber_finOp_fuse_cast {n n' a a' b b' : ℕ} (hn : n' = n) {τ : Fin a' ≃ Fin a}
    {τ' : Fin b' ≃ Fin b} {q' : Fin (n + 2) ≃ Fin a} {u' : Fin (n' + 2) ≃ Fin a'}
    {q : Fin (n + 1) ≃ Fin b} {u : Fin (n' + 1) ≃ Fin b'} {e'' : DiscEmbeddings orientation a'}
    {e' : DiscEmbeddings orientation a} {f : DiscEmbeddings orientation b'}
    {e : DiscEmbeddings orientation b} {X'' : Fin a' → A} {X' : Fin a → A} {Z : Fin b' → A}
    {X : Fin b → A} (hm : e'' = Emb.select τ τ.injective e') (hmX : X'' = X' ∘ τ)
    (hq : numbered q' e' = (DiscConfiguration.pair n).precomp (numbered q e))
    (hqX : (DiscTuple.merge A n).obj (X' ∘ q') = X ∘ q)
    (hu : numbered u' e'' = (DiscConfiguration.pair n').precomp (numbered u f))
    (huX : (DiscTuple.merge A n').obj (X'' ∘ u') = Z ∘ u)
    (hm' : f = Emb.select τ' τ'.injective e) (hmX' : Z = X ∘ τ')
    (h₀ : τ (u' 0) = q' 0) (h₁ : τ (u' (Fin.succ 0)) = q' (Fin.succ 0)) :
    renumber σ τ hm hmX ≪≫ finOp σ (fuseOp σ n) q' q hq hqX =
      finOp σ (fuseOp σ n') u' u hu huX ≪≫ renumber σ τ' hm' hmX' := by
  subst hn
  exact renumber_finOp_fuse σ hm hmX hq hqX hu huX hm' hmX' h₀ h₁

/-- The comparison follows splittings in the family. -/
theorem besideIso_fuse (X : Fin 1 → A) {s : ℕ} (f : DiscEmbeddings orientation (s + 1))
    (Y : Fin (s + 2) → A)
    (h : numbered (backTwo s 1) (rightHalf (s + 2) ((DiscConfiguration.pair s).precomp f)) =
      (DiscConfiguration.pair (s + 1)).precomp (numbered (backFirst s 1) (rightHalf (s + 1) f)))
    (hX : (DiscTuple.merge A (s + 1)).obj (append X Y ∘ backTwo s 1) =
      (append X ((DiscTuple.merge A s).obj Y) : Fin (s + 1 + 1) → A) ∘ backFirst s 1) :
    finOp σ (fuseOp σ (s + 1)) (backTwo s 1) (backFirst s 1) h hX ≪≫
        besideIso σ ψ X f ((DiscTuple.merge A s).obj Y) =
      besideIso σ ψ X ((DiscConfiguration.pair s).precomp f) Y ≪≫
        whiskerLeftIso (X 0) (DiscValue.fuseAt σ.fuse f Y) := by
  have h₀ := renumber_finOp_fuse_cast σ (n := 1 + s) (Nat.add_comm s 1)
    (τ := slotFirst (s + 2)) (τ' := slotFirst (s + 1)) (rfl : rightHalf (s + 2) _ = _)
    (append_eq_comp_slotFirst X Y) (appendEmb_pair halvesBack f)
    (X := append (n := s + 1) ((DiscTuple.merge A s).obj Y) fun _ : Fin 1 => X 0)
    (q' := Equiv.refl _) (q := Equiv.refl _) rfl h hX (rfl : rightHalf (s + 1) f = _)
    (append_eq_comp_slotFirst X _) rfl rfl
  have h₂ : trailFuseAt σ halvesBack (fun _ : Fin 1 => X 0) f Y ≪≫
      besideAt σ ψ (X 0) f ((DiscTuple.merge A s).obj Y) =
        besideAt σ ψ (X 0) ((DiscConfiguration.pair s).precomp f) Y ≪≫
          whiskerLeftIso (X 0) (DiscValue.fuseAt σ.fuse f Y) :=
    Iso.ext (congr_app (congr_app ((besideHom σ ψ (X 0)).fuse_comm s) ⟨f⟩) Y)
  replace h₂ := (congrArg (· ≪≫ _)
    (trailFuseAt_eq_finOp σ halvesBack (fun _ : Fin 1 => X 0) f Y)).symm.trans h₂
  exact (Iso.trans_assoc _ _ _).symm.trans ((congrArg (· ≪≫ _) h₀.symm).trans
    ((Iso.trans_assoc _ _ _).trans ((congrArg (_ ≪≫ ·) h₂).trans
      (Iso.trans_assoc _ _ _).symm)))

omit [MonoidalPreadditive A] [MonoidalLinear k A]
  [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorLeft X)] in
/-- Renumberings pass a forgetting, at sums of any form. -/
theorem renumber_finOp_unit_cast {n n' a a' b b' : ℕ} (hn : n' = n) {τ : Fin a' ≃ Fin a}
    {τ' : Fin b' ≃ Fin b} {q' : Fin n ≃ Fin a} {u' : Fin n' ≃ Fin a'}
    {q : Fin (n + 1) ≃ Fin b} {u : Fin (n' + 1) ≃ Fin b'} {e'' : DiscEmbeddings orientation a'}
    {e' : DiscEmbeddings orientation a} {f : DiscEmbeddings orientation b'}
    {e : DiscEmbeddings orientation b} {X'' : Fin a' → A} {X' : Fin a → A} {Z : Fin b' → A}
    {X : Fin b → A} (hm : e'' = Emb.select τ τ.injective e') (hmX : X'' = X' ∘ τ)
    (hq : numbered q' e' = (DiscConfiguration.drop n).precomp (numbered q e))
    (hqX : (DiscTuple.addUnit A n).obj (X' ∘ q') = X ∘ q)
    (hu : numbered u' e'' = (DiscConfiguration.drop n').precomp (numbered u f))
    (huX : (DiscTuple.addUnit A n').obj (X'' ∘ u') = Z ∘ u)
    (hm' : f = Emb.select τ' τ'.injective e) (hmX' : Z = X ∘ τ') :
    renumber σ τ hm hmX ≪≫ finOp σ (unitOp σ n) q' q hq hqX =
      finOp σ (unitOp σ n') u' u hu huX ≪≫ renumber σ τ' hm' hmX' := by
  subst hn
  exact renumber_finOp_unit σ hm hmX hq hqX hu huX hm' hmX'

/-- The comparison follows forgettings in the family. -/
theorem besideIso_unit (X : Fin 1 → A) {s : ℕ} (f : DiscEmbeddings orientation (s + 1))
    (Y : Fin s → A)
    (h : numbered (Equiv.refl _) (rightHalf s ((DiscConfiguration.drop s).precomp f)) =
      (DiscConfiguration.drop (s + 1)).precomp (numbered (backFirst s 1) (rightHalf (s + 1) f)))
    (hX : (DiscTuple.addUnit A (s + 1)).obj (append X Y ∘ Equiv.refl _) =
      (append X ((DiscTuple.addUnit A s).obj Y) : Fin (s + 1 + 1) → A) ∘ backFirst s 1) :
    finOp σ (unitOp σ (s + 1)) (Equiv.refl _) (backFirst s 1) h hX ≪≫
        besideIso σ ψ X f ((DiscTuple.addUnit A s).obj Y) =
      besideIso σ ψ X ((DiscConfiguration.drop s).precomp f) Y ≪≫
        whiskerLeftIso (X 0) (DiscValue.unitAt σ.unit f Y) := by
  have h₀ := renumber_finOp_unit_cast σ (n := 1 + s) (Nat.add_comm s 1)
    (τ := slotFirst s) (τ' := slotFirst (s + 1)) (rfl : rightHalf s _ = _)
    (append_eq_comp_slotFirst X Y) (appendEmb_drop halvesBack f)
    (X := append (n := s + 1) ((DiscTuple.addUnit A s).obj Y) fun _ : Fin 1 => X 0)
    (q' := Equiv.refl _) (q := Equiv.refl _) rfl h hX (rfl : rightHalf (s + 1) f = _)
    (append_eq_comp_slotFirst X _)
  have h₂ : trailUnitAt σ halvesBack (fun _ : Fin 1 => X 0) f Y ≪≫
      besideAt σ ψ (X 0) f ((DiscTuple.addUnit A s).obj Y) =
        besideAt σ ψ (X 0) ((DiscConfiguration.drop s).precomp f) Y ≪≫
          whiskerLeftIso (X 0) (DiscValue.unitAt σ.unit f Y) :=
    Iso.ext (congr_app (congr_app ((besideHom σ ψ (X 0)).unit_comm s) ⟨f⟩) Y)
  replace h₂ := (congrArg (· ≪≫ _)
    (trailUnitAt_eq_finOp σ halvesBack (fun _ : Fin 1 => X 0) f Y)).symm.trans h₂
  exact (Iso.trans_assoc _ _ _).symm.trans ((congrArg (· ≪≫ _) h₀.symm).trans
    ((Iso.trans_assoc _ _ _).trans ((congrArg (_ ≪≫ ·) h₂).trans
      (Iso.trans_assoc _ _ _).symm)))

end FactorizationHomology.Bridge.HalfPlane

end
