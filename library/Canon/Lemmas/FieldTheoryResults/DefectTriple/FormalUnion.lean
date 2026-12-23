/-
Finite formal unions of the objects of a topological category with points.
-/
import Canon.Lemmas.InfinityCat.OperadicNerveMonoidal

/-!
# Formal unions

Let `A` be a topological category with a functor of points `UA`.  A formal union is a finite
sequence of objects of `A`; a morphism sends each of them by a morphism of `A` into one of the
target so that the map on points is injective.  This is the active part of the families of objects
of `A`, and it has all finite disjoint unions, by renumbering.  Selecting some of the objects gives
a part, and the maps into a part are embedded in those into the whole.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.FormalUnion UA`: the topological category, with `points`.
* `FieldTheoryResults.DefectTriple.FormalUnion.incl`, `isEmbedding_comp_incl`, `factor`: parts.
* `FieldTheoryResults.DefectTriple.FormalUnion.isDisjointUnion_part`,
  `FieldTheoryResults.DefectTriple.FormalUnion.isSymmetricMonoidal_proj`: disjoint unions.
-/

open CategoryTheory Topology InfinityCat Simplicial Opposite

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {A : Type 1} [Category.{0} A] [∀ X Y : A, TopologicalSpace (X ⟶ Y)]

/-- A finite formal union of objects: their number and the objects. -/
structure FormalUnion (UA : A ⥤ Type) : Type 1 where
  /-- The number of objects. -/
  card : ℕ
  /-- The objects. -/
  atom : Fin card → A

namespace FormalUnion

variable {UA : A ⥤ Type}

/-- The points of a formal union. -/
abbrev Pts (a : FormalUnion UA) : Type := Σ i : Fin a.card, UA.obj (a.atom i)

/-- An object of the target and a morphism to it for each object of the source. -/
abbrev Data (a b : FormalUnion UA) : Type :=
  ∀ i : Fin a.card, Σ j : Fin b.card, (a.atom i ⟶ b.atom j)

/-- The map of points given by objects and morphisms. -/
def mapPts {a b : FormalUnion UA} (F : Data a b) (p : a.Pts) : b.Pts :=
  ⟨(F p.1).1, UA.map (F p.1).2 p.2⟩

/-- The composite data. -/
def compData {a b c : FormalUnion UA} (F : Data a b) (G : Data b c) : Data a c :=
  fun i => ⟨(G (F i).1).1, (F i).2 ≫ (G (F i).1).2⟩

omit [∀ X Y : A, TopologicalSpace (X ⟶ Y)] in
/-- The points of a composite. -/
theorem mapPts_compData {a b c : FormalUnion UA} (F : Data a b) (G : Data b c) :
    mapPts (compData F G) = mapPts G ∘ mapPts F :=
  funext fun p => congrArg (Sigma.mk _) (UA.map_comp_apply _ _ p.2)

omit [∀ X Y : A, TopologicalSpace (X ⟶ Y)] in
/-- The points of the identity data. -/
theorem mapPts_id (a : FormalUnion UA) : mapPts (fun i => ⟨i, 𝟙 _⟩ : Data a a) = id :=
  funext fun p => congrArg (Sigma.mk _) (UA.map_id_apply _ p.2)

instance instCategory : Category.{0} (FormalUnion UA) where
  Hom a b := {F : Data a b // Function.Injective (mapPts F)}
  id a := ⟨fun i => ⟨i, 𝟙 _⟩, (mapPts_id a).symm ▸ Function.injective_id⟩
  comp F G := ⟨compData F.1 G.1, (mapPts_compData F.1 G.1).symm ▸ G.2.comp F.2⟩
  id_comp _ := Subtype.ext (funext fun _ => Sigma.ext rfl (heq_of_eq (Category.id_comp _)))
  comp_id _ := Subtype.ext (funext fun _ => Sigma.ext rfl (heq_of_eq (Category.comp_id _)))
  assoc _ _ _ := Subtype.ext (funext fun _ => Sigma.ext rfl (heq_of_eq (Category.assoc _ _ _)))

instance instTopologicalSpaceHom (a b : FormalUnion UA) : TopologicalSpace (a ⟶ b) :=
  inferInstanceAs (TopologicalSpace {F : Data a b // Function.Injective (mapPts F)})

/-- The object of the target of an object of the source. -/
def target {a b : FormalUnion UA} (f : a ⟶ b) (i : Fin a.card) : Fin b.card :=
  (f.1 i).1

/-- The targets are locally constant. -/
theorem isLocallyConstant_target (a b : FormalUnion UA) :
    IsLocallyConstant fun f : a ⟶ b => target f := by
  refine (IsLocallyConstant.iff_continuous _).2 (continuous_pi fun i => ?_)
  exact (continuous_sigma fun _ => continuous_const).comp
    ((continuous_apply i).comp continuous_subtype_val)

variable (hA : ∀ X Y Z : A, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2)

include hA in
/-- Composition is continuous. -/
theorem continuous_comp (a b c : FormalUnion UA) :
    Continuous fun p : (a ⟶ b) × (b ⟶ c) => p.1 ≫ p.2 := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  have h : Continuous fun p : (∀ j, Σ k : Fin c.card, (b.atom j ⟶ c.atom k)) ×
      (Σ j : Fin b.card, (a.atom i ⟶ b.atom j)) =>
        (⟨(p.1 p.2.1).1, p.2.2 ≫ (p.1 p.2.1).2⟩ : Σ k : Fin c.card, (a.atom i ⟶ c.atom k)) := by
    refine ProdSumDom.continuous_prod_sigma fun j => ?_
    have h2 : Continuous fun q : (a.atom i ⟶ b.atom j) × (Σ k : Fin c.card, (b.atom j ⟶ c.atom k))
        => (⟨q.2.1, q.1 ≫ q.2.2⟩ : Σ k : Fin c.card, (a.atom i ⟶ c.atom k)) :=
      ProdSumDom.continuous_prod_sigma fun k => continuous_sigmaMk.comp (hA _ _ _)
    exact h2.comp (continuous_snd.prodMk ((continuous_apply j).comp continuous_fst))
  exact h.comp ((continuous_subtype_val.comp continuous_snd).prodMk
    ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)))

variable (UA) in
/-- The functor of points. -/
def points : FormalUnion UA ⥤ Type where
  obj a := a.Pts
  map f := ↾mapPts f.1
  map_id a := ConcreteCategory.hom_ext _ _ (congrFun (mapPts_id a))
  map_comp f g := ConcreteCategory.hom_ext _ _ (congrFun (mapPts_compData f.1 g.1))

omit [∀ X Y : A, TopologicalSpace (X ⟶ Y)] in
/-- Morphisms are injective on points. -/
theorem injective_map {a b : FormalUnion UA} (f : a ⟶ b) :
    Function.Injective ((points UA).map f) :=
  f.2

/-! ### Parts -/

/-- The union of selected objects. -/
abbrev part {k : ℕ} (b : FormalUnion UA) (σ : Fin k → Fin b.card) : FormalUnion UA :=
  ⟨k, fun i => b.atom (σ i)⟩

variable {b : FormalUnion UA} {k : ℕ} {σ : Fin k → Fin b.card}

/-- The inclusion of selected objects. -/
def incl (hσ : Function.Injective σ) : part b σ ⟶ b :=
  ⟨fun i => ⟨σ i, 𝟙 _⟩, fun p q h => by
    obtain ⟨i, x⟩ := p
    obtain ⟨j, y⟩ := q
    have hij : i = j := hσ (congrArg Sigma.fst h)
    subst hij
    have h' : UA.map (𝟙 (b.atom (σ i))) x = UA.map (𝟙 (b.atom (σ i))) y :=
      eq_of_heq (Sigma.mk.inj h).2
    rw [UA.map_id_apply, UA.map_id_apply] at h'
    rw [h']⟩

include hA in
/-- Morphisms to selected objects are embedded in those to the whole. -/
theorem isEmbedding_comp_incl (hσ : Function.Injective σ) (a : FormalUnion UA) :
    IsEmbedding fun g : a ⟶ part b σ => g ≫ incl hσ := by
  refine IsEmbedding.of_comp ((continuous_comp hA _ _ _).comp
    (continuous_id.prodMk continuous_const)) continuous_subtype_val ?_
  let r : ∀ i : Fin a.card, (Σ j : Fin k, (a.atom i ⟶ b.atom (σ j))) →
      Σ j : Fin b.card, (a.atom i ⟶ b.atom j) :=
    fun i => Sigma.map σ fun _ g => g
  have h : (Subtype.val ∘ fun g : a ⟶ part b σ => g ≫ incl hσ) = Pi.map r ∘ Subtype.val :=
    funext fun g => funext fun i => Sigma.ext rfl (heq_of_eq (Category.comp_id _))
  rw [h]
  refine (IsEmbedding.piMap fun i => ?_).comp IsEmbedding.subtypeVal
  exact (@isEmbedding_sigmaMap (Fin k) (Fin b.card) (fun j => (a.atom i ⟶ b.atom (σ j)))
    (fun j => (a.atom i ⟶ b.atom j)) _ _ σ (fun _ g => g) hσ).2 fun _ => IsEmbedding.id

omit [∀ X Y : A, TopologicalSpace (X ⟶ Y)] in
/-- A morphism with all targets selected factors through the selected objects. -/
theorem exists_comp_incl_eq (hσ : Function.Injective σ) {a : FormalUnion UA} (f : a ⟶ b)
    (h : ∀ i, target f i ∈ Set.range σ) : ∃ g : a ⟶ part b σ, g ≫ incl hσ = f := by
  have h' : ∀ i, ∃ q : Σ j : Fin k, (a.atom i ⟶ b.atom (σ j)), Sigma.map σ (fun _ g => g) q =
      f.1 i := fun i => by
    obtain ⟨j, hj⟩ := h i
    obtain ⟨j', g, he⟩ : ∃ (j' : Fin b.card) (g : a.atom i ⟶ b.atom j'), f.1 i = ⟨j', g⟩ :=
      ⟨_, _, rfl⟩
    have hj' : σ j = j' := hj.trans (congrArg Sigma.fst he)
    subst hj'
    exact ⟨⟨j, g⟩, he.symm⟩
  choose G hG using h'
  have e : compData G (incl hσ).1 = f.1 := funext fun i =>
    (congrArg (Sigma.mk (σ (G i).1)) (Category.comp_id (G i).2)).trans (hG i)
  refine ⟨⟨G, Function.Injective.of_comp (f := mapPts (incl hσ).1) ?_⟩, Subtype.ext e⟩
  rw [← mapPts_compData G (incl hσ).1, e]
  exact f.2

/-! ### Disjoint unions -/

include hA in
/-- Complementary selections exhibit a formal union as disjoint union. -/
theorem isDisjointUnion_part {ι : Type} {k : ι → ℕ} (σ : ∀ j, Fin (k j) → Fin b.card)
    (hσ : Function.Bijective fun p : Σ j, Fin (k j) => σ p.1 p.2) :
    IsDisjointUnion (points UA) (fun j => part b (σ j)) b
      fun j => incl fun _ _ h =>
        eq_of_heq (Sigma.mk.inj (hσ.1 (a₁ := ⟨j, _⟩) (a₂ := ⟨j, _⟩) h)).2 := by
  let e : (Σ j, Fin (k j)) ≃ Fin b.card := Equiv.ofBijective _ hσ
  refine ⟨fun j => injective_map _, fun j j' hjj' => Set.disjoint_left.2 ?_, ?_, fun Z => ?_,
    fun Z f _ hd => ?_⟩
  · rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    exact hjj' (congrArg Sigma.fst (hσ.1 (a₁ := ⟨j', q.1⟩) (a₂ := ⟨j, p.1⟩)
      (congrArg Sigma.fst hq))).symm
  · refine Set.eq_univ_of_forall fun p => ?_
    obtain ⟨c, x⟩ := p
    obtain ⟨⟨j, i⟩, rfl⟩ := hσ.2 c
    exact Set.mem_iUnion.2 ⟨j, ⟨i, x⟩, congrArg (Sigma.mk _) (UA.map_id_apply _ x)⟩
  · let Y : Fin b.card → Type := fun c => Σ t : Fin Z.card, (b.atom c ⟶ Z.atom t)
    let r : (∀ j, part b (σ j) ⟶ Z) → ∀ c, Y c := fun f =>
      Homeomorph.piCongrLeft (Y := Y) e fun p => (f p.1).1 p.2
    refine IsEmbedding.of_comp (continuous_pi fun j => (continuous_comp hA _ _ _).comp
      (continuous_const.prodMk continuous_id)) (g := r) ?_ ?_
    · exact (Homeomorph.continuous _).comp (continuous_pi fun p => (continuous_apply p.2).comp
        (continuous_subtype_val.comp (continuous_apply p.1)))
    · refine (congrArg IsEmbedding (funext fun g => funext fun c => ?_)).mpr
        (IsEmbedding.subtypeVal (p := fun F : Data b Z => Function.Injective (mapPts F)))
      obtain ⟨p, rfl⟩ := e.surjective c
      refine (Homeomorph.piCongrLeft_apply_apply (Y := Y) e _ p).trans ?_
      exact congrArg (Sigma.mk _) (Category.id_comp _)
  · let Y : Fin b.card → Type := fun c => Σ t : Fin Z.card, (b.atom c ⟶ Z.atom t)
    let F : Data b Z := Homeomorph.piCongrLeft (Y := Y) e fun p => (f p.1).1 p.2
    have hF : ∀ j i, F (σ j i) = (f j).1 i := fun j i =>
      Homeomorph.piCongrLeft_apply_apply (Y := Y) e _ ⟨j, i⟩
    have hm : ∀ j i (x : UA.obj (b.atom (σ j i))),
        mapPts F ⟨σ j i, x⟩ = mapPts (f j).1 ⟨i, x⟩ := fun j i x =>
      congrArg (fun q : Σ t : Fin Z.card, (b.atom (σ j i) ⟶ Z.atom t) =>
        (⟨q.1, UA.map q.2 x⟩ : Z.Pts)) (hF j i)
    refine ⟨⟨F, ?_⟩, fun j => Subtype.ext (funext fun i => ?_)⟩
    · rintro ⟨c, x⟩ ⟨c', x'⟩ h
      obtain ⟨⟨j, i⟩, rfl⟩ := hσ.2 c
      obtain ⟨⟨j', i'⟩, rfl⟩ := hσ.2 c'
      replace h : mapPts (f j).1 ⟨i, x⟩ = mapPts (f j').1 ⟨i', x'⟩ :=
        (hm j i x).symm.trans (h.trans (hm j' i' x'))
      by_cases hjj' : j = j'
      · subst hjj'
        obtain ⟨rfl, hx⟩ := Sigma.mk.inj ((f j).2 h)
        exact Sigma.ext rfl hx
      · exact absurd ⟨⟨i', x'⟩, h.symm⟩ (Set.disjoint_left.1 (hd hjj') ⟨⟨i, x⟩, rfl⟩)
    · refine Eq.trans ?_ (hF j i)
      exact congrArg (Sigma.mk _) (Category.id_comp _)

include hA in
/-- Finitely many formal unions have a disjoint union made of their objects. -/
theorem exists_isDisjointUnion (ι : Type) [Finite ι] (M : ι → FormalUnion UA) :
    ∃ (S : FormalUnion UA) (inc : ∀ i, M i ⟶ S), IsDisjointUnion (points UA) M S inc ∧
      ∀ P : A → Prop, (∀ i c, P ((M i).atom c)) → ∀ c, P (S.atom c) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (Σ i, Fin (M i).card)
  let S : FormalUnion UA := ⟨n, fun c => (M (e.symm c).1).atom (e.symm c).2⟩
  let s : ∀ i, Fin (M i).card → Fin S.card := fun i c => e ⟨i, c⟩
  have h : (fun i => part S (s i)) = M := funext fun i => by
    refine congrArg (FormalUnion.mk (UA := UA) (M i).card) (funext fun c => ?_)
    exact congrArg (fun p : Σ i, Fin (M i).card => (M p.1).atom p.2) (e.symm_apply_apply ⟨i, c⟩)
  have hs : Function.Bijective fun p : Σ i, Fin (M i).card => s p.1 p.2 :=
    (funext fun p => rfl : (fun p : Σ i, Fin (M i).card => s p.1 p.2) = e) ▸ e.bijective
  have key : ∀ N : ι → FormalUnion UA, (fun i => part S (s i)) = N →
      ∃ inc : ∀ i, N i ⟶ S, IsDisjointUnion (points UA) N S inc := by
    rintro _ rfl
    exact ⟨_, isDisjointUnion_part hA s hs⟩
  obtain ⟨inc, hinc⟩ := key M h
  exact ⟨S, inc, hinc, fun P hP c => hP _ _⟩

variable (UA) in
/-- The empty union. -/
def empty : FormalUnion UA :=
  ⟨0, Fin.elim0⟩

omit [∀ X Y : A, TopologicalSpace (X ⟶ Y)] in
/-- The empty union has no points. -/
instance : IsEmpty ((points UA).obj (empty UA)) :=
  ⟨fun p => p.1.elim0⟩

omit [∀ X Y : A, TopologicalSpace (X ⟶ Y)] in
/-- The empty union maps uniquely to every union. -/
theorem nonempty_unique_empty_hom (Z : FormalUnion UA) : Nonempty (Unique (empty UA ⟶ Z)) :=
  ⟨⟨⟨⟨fun i => i.elim0, fun p => p.1.elim0⟩⟩, fun _ => Subtype.ext (funext fun i => i.elim0)⟩⟩

include hA in
/-- The disjoint union of two unions. -/
theorem exists_isBinaryDisjointUnion (a c : FormalUnion UA) :
    ∃ (S : FormalUnion UA) (inl : a ⟶ S) (inr : c ⟶ S),
      IsBinaryDisjointUnion (points UA) a c S inl inr ∧
      ∀ P : A → Prop, (∀ i, P (a.atom i)) → (∀ i, P (c.atom i)) → ∀ i, P (S.atom i) := by
  obtain ⟨S, inc, ⟨hi, hd, hc, hE, hl⟩, hP⟩ :=
    exists_isDisjointUnion hA Bool fun i : Bool => Bool.rec a c i
  refine ⟨S, inc false, inc true, ⟨⟨hi false, hi true⟩, hd Bool.false_ne_true, ?_, fun Z => ?_,
    fun Z f g hf hg hfg => ?_⟩, fun P ha hc' => hP P fun i => Bool.rec ha hc' i⟩
  · refine Eq.trans ?_ hc
    ext x
    simp only [Set.mem_union, Set.mem_iUnion, Bool.exists_bool]
  · refine IsEmbedding.of_comp (((continuous_comp hA _ _ _).comp
      (continuous_const.prodMk continuous_id)).prodMk ((continuous_comp hA _ _ _).comp
      (continuous_const.prodMk continuous_id)))
      (g := fun p i => Bool.rec (motive := fun i => Bool.rec a c i ⟶ Z) p.1 p.2 i)
      (continuous_pi fun i => by cases i; exacts [continuous_fst, continuous_snd]) ?_
    convert hE Z using 1
    funext g i
    cases i <;> rfl
  · obtain ⟨h, hh⟩ := hl Z (fun i => Bool.rec f g i) (fun i => Bool.rec hf hg i) fun i j hij => by
      cases i <;> cases j <;> first
        | exact absurd rfl hij
        | exact hfg
        | exact hfg.symm
    exact ⟨h, hh false, hh true⟩

include hA in
/-- **Formal unions under disjoint union form a symmetric monoidal ∞-category.** -/
theorem isSymmetricMonoidal_proj :
    IsSymmetricMonoidal (OperadicNerve.proj (points UA) (continuous_comp hA)) :=
  OperadicNerve.isSymmetricMonoidal_proj (points UA) (continuous_comp hA)
    ⟨empty UA, inferInstance, nonempty_unique_empty_hom⟩ fun a c =>
      let ⟨S, inl, inr, h, _⟩ := exists_isBinaryDisjointUnion hA a c
      ⟨S, inl, inr, h⟩

end FormalUnion

end FieldTheoryResults.DefectTriple

end
