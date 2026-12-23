import Canon.AlgebraicTopology.TQFT.Defect.GrayDuals

open CategoryTheory MonoidalCategory

noncomputable section

namespace GrayDualsSanity

universe u v w

attribute [local instance] DefectData₃.edgeQuiver

/-- One bulk label, no surface or line labels. -/
def loopData : DefectData₃.{0} where
  D3 := Unit
  D2 := PEmpty
  D1 := PEmpty
  source x := x.elim
  target x := x.elim
  fold x := x.elim
  fold_chain x := x.elim

/-- The letter `u ∈ D₃` of `K_{loopData}`, a loop. -/
def loopEdge : @Quiver.Hom loopData.D3 loopData.edgeQuiver () () := ⟨⟨.inl (), rfl, rfl⟩⟩

/-- The one-letter word `u` of `F_d^p K_{loopData}`. -/
def loopWord : Computad.Hom1 loopData.computad.double () () :=
  Computad.ofEdge (K := loopData.computad.double) (Sum.inl loopEdge)

/-- Positive letters minus negative letters of a word of `K_d`. -/
def net {a b : loopData.computad.double.Obj}
    (p : @Quiver.Path _ loopData.computad.double.quiver a b) : ℤ :=
  Quiver.Path.rec (motive := fun _ _ => ℤ) 0
    (fun _ e n => n + Sum.elim (fun _ => (1 : ℤ)) (fun _ => -1) e) p

/-- The net count is additive under concatenation of words. -/
theorem net_comp {a b c : loopData.computad.double.Obj}
    (p : @Quiver.Path _ loopData.computad.double.quiver a b)
    (q : @Quiver.Path _ loopData.computad.double.quiver b c) : net (p.comp q) = net p + net q := by
  induction q with
  | nil => exact (add_zero _).symm
  | cons q e ih => exact (congrArg (· + _) ih).trans (add_assoc _ _ _)

/-- The net count of a 1-morphism, read off its path. -/
def N {a b : loopData.computad.double.Obj} (f : Computad.Hom1 loopData.computad.double a b) : ℤ :=
  net (f.1 .nil)

/-- The net count of 1-morphisms is additive under composition. -/
theorem N_comp {a b c : loopData.computad.double.Obj}
    (f : Computad.Hom1 loopData.computad.double a b)
    (g : Computad.Hom1 loopData.computad.double b c) : N (f.comp g) = N f + N g := by
  obtain ⟨p, hp⟩ := f.2
  show net (f.1 (g.1 .nil)) = net (f.1 .nil) + net (g.1 .nil)
  simp only [hp, net_comp, Quiver.Path.comp_nil]

/-- The net count of the 1-morphism of a word is the net count of the word. -/
theorem N_ofPath {a b : loopData.computad.double.Obj}
    (p : @Quiver.Path _ loopData.computad.double.quiver a b) :
    N (Computad.ofPath (K := loopData.computad.double) p) = net p := by
  have hv : ∀ {b' c : loopData.computad.double.Obj}
      (p' : @Quiver.Path _ loopData.computad.double.quiver a b')
      (q : @Quiver.Path _ loopData.computad.double.quiver b' c),
      (Computad.ofPath (K := loopData.computad.double) p').1 q = p'.comp q := by
    intro b' c p'
    induction p' generalizing c with
    | nil => intro q; exact (Quiver.Path.nil_comp q).symm
    | cons p' e ih => intro q; exact (ih _).trans (Quiver.Path.comp_assoc p' e.toPath q).symm
  show net ((Computad.ofPath (K := loopData.computad.double) p).1 .nil) = net p
  rw [hv]; rfl

/-- Every formal 2-cell term preserves the net count: each generator of `K_{loopData}` (an
empty-word cell, or a coevaluation or evaluation of a letter) has equal counts on both sides. -/
theorem N_eq_of_term {a b : loopData.computad.double.Obj}
    {f g : Computad.Hom1 loopData.computad.double a b} (t : Computad.Term f g) : N f = N g := by
  induction t with
  | gen c =>
    rw [N_ofPath, N_ofPath]
    cases c with
    | @cell _ _ u v c =>
      rcases c with ⟨⟨x, _⟩⟩ | ⟨⟨hu, hv⟩⟩
      · exact PEmpty.elim x
      · cases u with
        | nil => cases v with
          | nil => rfl
          | cons => exact absurd hv (Nat.succ_ne_zero _)
        | cons => exact absurd hu (Nat.succ_ne_zero _)
    | coev e => rfl
    | ev e => rfl
    | coev' e => rfl
    | ev' e => rfl
  | id f => rfl
  | comp _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | whiskerLeft f _ ih => rw [N_comp, N_comp, ih]
  | whiskerRight h _ ih => rw [N_comp, N_comp, ih]

/-- Every 2-morphism of `F_d^p K_{loopData}` preserves the net count of 1-morphisms. -/
theorem N_eq_of_hom {a b : loopData.computad.FreePivotalPreTwoCategory} {f g : a ⟶ b}
    (η : f ⟶ g) : N f = N g := by
  obtain ⟨t⟩ := η
  exact N_eq_of_term t

/-- Equivalence of parallel 1-morphisms of `F_d^p K_D` is reflexive (identity 2-morphism),
transitive (vertical composite) and a congruence for whiskering on either side.
Catalogue: qt-def-equivalence-of-parallel-1-morphisms-in-f-d-p-k-d. -/
theorem homEquivalent_refl_trans_whisker (D : DefectData₃.{u})
    {a b c d : D.computad.FreePivotalPreTwoCategory} :
    (∀ f : a ⟶ b, D.HomEquivalent f f) ∧
      (∀ {f g h : a ⟶ b}, D.HomEquivalent f g → D.HomEquivalent g h → D.HomEquivalent f h) ∧
      (∀ (e : c ⟶ a) {f g : a ⟶ b} (i : b ⟶ d),
        D.HomEquivalent f g → D.HomEquivalent ((e ≫ f) ≫ i) ((e ≫ g) ≫ i)) :=
  ⟨fun f => ⟨𝟙 f⟩, fun ⟨α⟩ ⟨β⟩ => ⟨α ≫ β⟩,
    fun e _ _ i ⟨α⟩ => ⟨PreTwoCategory.whiskerRight (PreTwoCategory.whiskerLeft e α) i⟩⟩

/-- `1_b` is equivalent to `X# ⊙ X` for every word `X` of `F_d^p K_D`, through `coev_X`.
Catalogue: qt-def-equivalence-of-parallel-1-morphisms-in-f-d-p-k-d. -/
theorem homEquivalent_id_sharp_comp (D : DefectData₃.{u}) {a b : D.D3}
    (p : @Quiver.Path _ D.computad.double.quiver a b) :
    D.HomEquivalent (a := b) (b := b) (Computad.Hom1.id (K := D.computad.double) b)
      ((Computad.wordDual (K := D.computad) p).comp (Computad.ofPath p)) :=
  ⟨Computad.Free.homMk (Computad.wordCoev (K := D.computad) p)⟩

/-- The loop word `u` is not equivalent to the empty word: not every pair of parallel
1-morphisms is equivalent.
Catalogue: qt-def-equivalence-of-parallel-1-morphisms-in-f-d-p-k-d. -/
theorem not_homEquivalent_loopWord :
    ¬ loopData.HomEquivalent (a := ()) (b := ()) loopWord
      (Computad.Hom1.id (K := loopData.computad.double) ()) := by
  rintro ⟨η⟩
  have h := N_eq_of_hom η
  change (0 : ℤ) + 1 = 0 at h
  omega

/-- In `T_D̂` the class of the loop word `u` is not the identity: the classes are those of the
equivalence generated by 2-morphisms, not coarser.
Catalogue: qt-con-gray-category-with-duals-t-d. -/
theorem grayHat_loopWord_ne_id (k : Type) [Field k] :
    letI := loopData.grayHatGroupoid
    (⟨Quot.mk _ loopWord⟩ : (loopData.grayHat k).Hom () ()) ≠ (loopData.grayHat k).id () := by
  intro h
  let _ := loopData.grayHatGroupoid
  have h' := Quot.eqvGen_exact (r := @DefectData₃.HomEquivalent loopData () ()) (a := loopWord)
    (b := Computad.Hom1.id (K := loopData.computad.double) ())
    (congrArg GrayCategory.OfGroupoidHom.hom h)
  have key : ∀ {f g : Computad.Hom1 loopData.computad.double () ()},
      Relation.EqvGen (@DefectData₃.HomEquivalent loopData () ()) f g → N f = N g := by
    intro f g hfg
    induction hfg with
    | rel x y hxy => obtain ⟨η⟩ := hxy; exact N_eq_of_hom η
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have h'' := key h'
  change (0 : ℤ) + 1 = 0 at h''
  omega

/-- In `GrayCategory.ofGroupoid k X` the dual of `f` is any right inverse `g` of `f`. -/
theorem sharp_eq_of_comp {X : Type u} [Groupoid.{v} X] (k : Type w) [Field k] {a b : X}
    (f : a ⟶ b) (g : b ⟶ a) (h : f ≫ g = 𝟙 a) :
    (GrayCategory.ofGroupoidDuals k X).sharp ⟨f⟩ = ⟨g⟩ :=
  congrArg GrayCategory.OfGroupoidHom.mk (IsIso.inv_eq_of_hom_inv_id h)

/-- In `T_D̂` the dual of the class of a word `X` is the class of `X#`.
Catalogue: qt-con-gray-category-with-duals-t-d. -/
theorem grayHat_sharp_mk (D : DefectData₃.{u}) (k : Type) [Field k] {a b : D.D3}
    (p : @Quiver.Path _ D.computad.double.quiver a b) :
    letI := D.grayHatGroupoid
    (D.grayHatDuals k).sharp (a := a) (b := b)
        ⟨Quot.mk _ (Computad.ofPath (K := D.computad.double) p)⟩ =
      ⟨Quot.mk _ (Computad.wordDual (K := D.computad) p)⟩ :=
  letI := D.grayHatGroupoid
  sharp_eq_of_comp k _ _ (Quot.sound ⟨Computad.Free.homMk (Computad.wordEv (K := D.computad) p)⟩)

/-- In `T_D̂` there is at most one 2-morphism `f ⟶ g`, and there is one exactly when `f = g`:
the 2-morphisms are identities.
Catalogue: qt-con-gray-category-with-duals-t-d. -/
theorem grayHat_twoHom_subsingleton (D : DefectData₃.{u}) (k : Type w) [Field k] {a b : D.D3}
    (f g : (D.grayHat k).Hom a b) : Subsingleton (f ⟶ g) ∧ (Nonempty (f ⟶ g) ↔ f = g) :=
  ⟨⟨fun ⟨_⟩ ⟨_⟩ => rfl⟩, ⟨fun ⟨η⟩ => η.down, fun h => ⟨⟨h⟩⟩⟩⟩

/-- In `T_D̂` the 3-morphisms between two 2-morphisms form a line over `k`.
Catalogue: qt-con-gray-category-with-duals-t-d. -/
theorem finrank_threeHom (D : DefectData₃.{u}) (k : Type w) [Field k] {a b : D.D3}
    {f g : (D.grayHat k).Hom a b} (X Y : f ⟶ g) : Module.finrank k (X ⟶ Y) = 1 :=
  Module.finrank_self k

/-- In `T_D̂` the endomorphisms of a 2-morphism are the scalars: `End(X) ≃ k` as `k`-vector spaces,
composition is multiplication, and the identity is not `0`.
Catalogue: qt-con-gray-category-with-duals-t-d. -/
theorem grayHat_end_equiv (D : DefectData₃.{u}) (k : Type w) [Field k] {a b : D.D3}
    {f g : (D.grayHat k).Hom a b} (X : f ⟶ g) :
    Nonempty ((X ⟶ X) ≃ₗ[k] k) ∧
      (∀ φ ψ : X ⟶ X, (show k from φ ≫ ψ) = (show k from φ) * (show k from ψ)) ∧
      (𝟙 X : X ⟶ X) ≠ 0 :=
  ⟨⟨LinearEquiv.refl k k⟩, fun _ _ => rfl, one_ne_zero⟩

/-- In `T_D̂` the `#`-dual of a 1-morphism is its inverse: `f# ⊙ f = 1` and `f ⊙ f# = 1`.
Catalogue: qt-con-gray-category-with-duals-t-d. -/
theorem grayHatDuals_sharp (D : DefectData₃.{u}) (k : Type w) [Field k] {a b : D.D3}
    (f : (D.grayHat k).Hom a b) :
    letI := D.grayHatGroupoid
    ((D.grayHatDuals k).sharp f).hom ≫ f.hom = 𝟙 b ∧
      f.hom ≫ ((D.grayHatDuals k).sharp f).hom = 𝟙 a :=
  letI := D.grayHatGroupoid
  ⟨IsIso.inv_hom_id f.hom, IsIso.hom_inv_id f.hom⟩

/-- In `T_D̂` the triangulator `τ_f` is the scalar `1` (and so is its inverse).
Catalogue: qt-con-gray-category-with-duals-t-d. -/
theorem grayHatDuals_triangulator (D : DefectData₃.{u}) (k : Type w) [Field k] {a b : D.D3}
    (f : (D.grayHat k).Hom a b) :
    (show k from ((D.grayHatDuals k).triangulator f).hom) = 1 ∧
      (show k from ((D.grayHatDuals k).triangulator f).inv) = 1 :=
  ⟨rfl, rfl⟩

/-- The Gray category `GrayCategory.ofGroupoid k X` of a groupoid `X` is `k`-linear: whiskering is
the identity on 3-morphisms, and `f ⊙ -`, `- ⊙ g` multiply by `1`.
Catalogue: qt-con-gray-category-with-duals-t-d. -/
theorem ofGroupoid_isLinear (k : Type w) [Field k] (X : Type u) [Groupoid.{v} X] :
    (GrayCategory.ofGroupoid k X).IsLinear k where
  whiskerLeft _ _ _ := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  whiskerRight _ _ _ := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  compLeft := by intros; exact ⟨fun _ _ => mul_add _ _ _, fun _ _ => mul_left_comm _ _ _⟩
  compRight := by intros; exact ⟨fun _ _ => add_mul _ _ _, fun _ _ => mul_assoc _ _ _⟩

/-- `T_D̂` is a `k`-linear Gray category.
Catalogue: qt-con-gray-category-with-duals-t-d. -/
theorem grayHat_isLinear (D : DefectData₃.{u}) (k : Type w) [Field k] :
    (D.grayHat k).IsLinear k :=
  @ofGroupoid_isLinear k _ D.D3 D.grayHatGroupoid

/-- Degenerate case: defect data with no bulk labels (`D₃ = ∅`) give the empty Gray category.
Catalogue: qt-con-gray-category-with-duals-t-d. -/
theorem grayHat_empty (D : DefectData₃.{u}) (k : Type w) [Field k] (hD : IsEmpty D.D3) :
    IsEmpty (D.grayHat k).Obj :=
  hD

/-- The Gray category `G` of a group has exactly one object.
Catalogue: qt-con-the-gray-category-with-duals-g-built-from-a-group-g. -/
theorem ofGroup_obj_unique (k : Type w) [Field k] (G : Type v) [Group G] :
    Subsingleton (GrayCategory.ofGroup k G).Obj ∧ Nonempty (GrayCategory.ofGroup k G).Obj :=
  ⟨⟨fun _ _ => rfl⟩, ⟨()⟩⟩

/-- The 1-morphisms of `G` are the elements of `G`, with `g ⊙ f = g f` (that is, `f ≫ g = g * f`).
Catalogue: qt-con-the-gray-category-with-duals-g-built-from-a-group-g. -/
theorem ofGroup_hom_equiv (k : Type w) [Field k] (G : Type v) [Group G] :
    ∃ e : (GrayCategory.ofGroup k G).Hom () () ≃ G,
      ∀ f g, e (((GrayCategory.ofGroup k G).comp () () ()).obj (f, g)) = e g * e f :=
  ⟨⟨fun f => f.hom, fun x => ⟨x⟩, fun _ => rfl, fun _ => rfl⟩,
    fun f g => SingleObj.comp_as_mul (M := G) f.hom g.hom⟩

/-- In `G` the `#`-dual of `g` is `g⁻¹`.
Catalogue: qt-con-the-gray-category-with-duals-g-built-from-a-group-g. -/
theorem ofGroupDuals_sharp (k : Type w) [Field k] (G : Type v) [Group G] (x : G) :
    ((GrayCategory.ofGroupDuals k G).sharp (a := ()) (b := ()) ⟨x⟩).hom = x⁻¹ :=
  SingleObj.inv_as_inv (G := G) (x := ()) (y := ()) x

/-- `G` is a `k`-linear Gray category.
Catalogue: qt-con-the-gray-category-with-duals-g-built-from-a-group-g. -/
theorem ofGroup_isLinear (k : Type w) [Field k] (G : Type v) [Group G] :
    (GrayCategory.ofGroup k G).IsLinear k :=
  ofGroupoid_isLinear k (SingleObj G)

/-- The linear Gray category with duals `G` of the symmetric group `G = S₃` over `ℚ`: one object,
1-morphisms the six permutations of `Fin 3`, identity 2-morphisms, 3-morphisms `ℚ`.
See more: Carqueville–Meusburger–Schaumann, 3-dimensional defect TQFTs and their tricategories,
  §4.3.2, unnumbered, prose (before Lemma 4.9).
Catalogue: qt-con-the-gray-category-with-duals-g-built-from-a-group-g. -/
abbrev scalarGrayPermThree : GrayCategory.{0, 0, 0, 0} :=
  GrayCategory.ofGroup ℚ (Equiv.Perm (Fin 3))

/-- The 1-morphism of `scalarGrayPermThree` given by the transposition `(0 1)` of `Fin 3`. CMS §4.3.2, pdf p. 55, the Gray category `G` of a group is the source's example).
Catalogue: qt-con-gray-category-with-duals-t-d. -/
def scalarGrayPermThreeSwap :
    GrayCategory.OfGroupoidHom ℚ (X := SingleObj (Equiv.Perm (Fin 3))) () () :=
  ⟨Equiv.swap 0 1⟩

/-- The 1-morphisms of `scalarGrayPermThree` do not commute: `⊙` is not symmetric.
Catalogue: qt-con-the-gray-category-with-duals-g-built-from-a-group-g. -/
theorem scalarGrayPermThree_not_comm :
    ∃ f g : scalarGrayPermThree.Hom () (),
      (scalarGrayPermThree.comp () () ()).obj (f, g) ≠
        (scalarGrayPermThree.comp () () ()).obj (g, f) := by
  refine ⟨⟨Equiv.swap 0 1⟩, ⟨Equiv.swap 1 2⟩, fun h => ?_⟩
  have h' := congrArg GrayCategory.OfGroupoidHom.hom h
  change (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1) = Equiv.swap 0 1 * Equiv.swap 1 2 at h'
  exact absurd (congrArg (fun σ : Equiv.Perm (Fin 3) => σ 0) h') (by decide)

/-- In `scalarGrayPermThree` the dual of a transposition is itself.
Catalogue: qt-con-the-gray-category-with-duals-g-built-from-a-group-g. -/
theorem scalarGrayPermThree_sharp_swap :
    (GrayCategory.ofGroupDuals ℚ (Equiv.Perm (Fin 3))).sharp (a := ()) (b := ())
      scalarGrayPermThreeSwap = scalarGrayPermThreeSwap :=
  sharp_eq_of_comp ℚ _ _ (by
    change (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) = 1
    exact Equiv.swap_mul_self 0 1)

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [BraidedCategory C]
  [RibbonCategory C] [IsAbsolutelySimple ℂ (𝟙_ C)]

/-- In `D^C` a line with a single adjacent surface folds to the one-letter word `(∗, +)`.
Catalogue: qt-con-defect-data-d-c-associated-to-a-modular-tensor-category. -/
theorem ofModularCategory_fold_one (hC : RibbonCategory.IsModular C) (X : C) :
    (DefectData₃.ofModularCategory C hC).fold (X, 1) =
      .inr (([(PUnit.unit, (1 : ℤˣ))] : List (PUnit.{u + 1} × ℤˣ)) : Cycle (PUnit.{u + 1} × ℤˣ)) :=
  rfl

/-- In `D^C` the folding word of `(X, m)` has `m` letters, the first positive, all others negative.
Catalogue: qt-con-defect-data-d-c-associated-to-a-modular-tensor-category. -/
theorem ofModularCategory_fold_word (hC : RibbonCategory.IsModular C) (X : C) (m : ℕ+) :
    ∃ l : List (PUnit.{u + 1} × ℤˣ),
      (DefectData₃.ofModularCategory C hC).fold (X, m) = .inr (l : Cycle (PUnit.{u + 1} × ℤˣ)) ∧
      l.length = m ∧ l.head? = some (PUnit.unit, 1) ∧ ∀ i ∈ l.tail, i.2 = -1 := by
  refine ⟨_, rfl, ?_, rfl, fun i hi => by rw [(List.mem_replicate.1 hi).2]⟩
  have := m.pos
  simp only [List.length_cons, List.length_replicate]
  omega

/-- `D^C` has one bulk label and one surface label.
Catalogue: qt-con-defect-data-d-c-associated-to-a-modular-tensor-category. -/
theorem ofModularCategory_D3_D2 (hC : RibbonCategory.IsModular C) :
    Nonempty ((DefectData₃.ofModularCategory C hC).D3 ≃ Unit) ∧
      Nonempty ((DefectData₃.ofModularCategory C hC).D2 ≃ Unit) :=
  ⟨⟨Equiv.punitEquivPUnit⟩, ⟨Equiv.punitEquivPUnit⟩⟩

end GrayDualsSanity
