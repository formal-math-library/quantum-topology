import Canon.Lemmas.BordismPresentation.StringNet.Normal.Realise.EdgeSlide
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Realise.WordMap

/-!
# Morphisms slide along the edges of a graph

Morphisms `g e` on the edges `e` of a graph may act on the colours of the vertices at the starts
of the edges or, dualised, at their ends: local functions do not see the difference, if the edges on
which `g` is not an identity have straight stretches everywhere.

## Main definitions and results

* `BordismPresentation.StringNets.Slides`: a function does not see the difference.
* `BordismPresentation.StringNets.IsLocalIn.slides`: local functions do not.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous Set Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w z s v u

section Words

variable {C : Type u} [Category.{v} C]

/-- A transport after an identity up to transports. -/
theorem transport_of_heq_id {W A B A' L L' : C} (x : W ⟶ A) {m : A ⟶ B} (hm : HEq m (𝟙 A'))
    (hA : A = A') (hB : B = A') (p : A = L) (q : L = L') (r : B = L') :
    (x ≫ eqToHom p) ≫ eqToHom q = x ≫ m ≫ eqToHom r := by
  subst hA hB p q
  cases eq_of_heq hm
  simp

/-- A transport past a conjugate. -/
theorem transport_of_conj {W A B L L' : C} (x : W ⟶ A) {m : A ⟶ B} {f : L ⟶ L'} {a : L = A}
    {b : B = L'} (h : eqToHom a ≫ m ≫ eqToHom b = f) (p : A = L) (r : B = L') :
    x ≫ m ≫ eqToHom r = (x ≫ eqToHom p) ≫ f := by
  subst h p
  simp

variable [MonoidalCategory C] [RightRigidCategory C]

/-- A transport acts on a signed strand towards its source as an identity. -/
theorem toSource_eqToHom_heq {X Y : C} (h : X = Y) : ∀ b : Bool,
    HEq (_root_.StringNet.toSource b (eqToHom h)) (𝟙 (_root_.StringNet.signed b X))
  | true => HEq.rfl
  | false => by subst h; exact heq_of_eq rightAdjointMate_id

/-- A transport acts on a signed strand towards its target as an identity. -/
theorem toTarget_eqToHom_heq {X Y : C} (h : X = Y) : ∀ b : Bool,
    HEq (_root_.StringNet.toTarget b (eqToHom h)) (𝟙 (_root_.StringNet.signed b X))
  | true => by subst h; exact HEq.rfl
  | false => by subst h; exact HEq.rfl

omit [RightRigidCategory C] in
/-- Two tensor products of morphisms in a row. -/
theorem comp_listMap_comp {L : Type*} {o o' o'' : L → C} {μ : ∀ a, o a ⟶ o' a}
    {ν : ∀ a, o' a ⟶ o'' a} {κ : ∀ a, o a ⟶ o'' a} (h : ∀ a, μ a ≫ ν a = κ a) {l : List L}
    {A B : C} (x : A ⟶ listObj o l) (y : listObj o'' l ⟶ B) :
    (x ≫ listMap μ l) ≫ listMap ν l ≫ y = x ≫ listMap κ l ≫ y := by
  obtain rfl := funext h
  rw [listMap_comp, Category.assoc, Category.assoc]

/-- The product of the colours of the half-edges at a vertex, over the half-edges. -/
theorem halfEdges_lineObj {n : ℕ} (col : Fin n → C) (l : List (Fin n × Bool)) :
    listObj (fun a => _root_.StringNet.signed a.2 (col a.1)) l =
      lineObj (l.map fun a => (col a.1, a.2)) :=
  listObj_map_eq (o := lineLetter) (s := fun a : Fin n × Bool => (col a.1, a.2)) fun _ _ => rfl

end Words

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {S : Type s}
  [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U : Set S} {M : Type w}

/-- The function `F` does not see whether the morphisms `g` on the edges of the graph `G` act at
the starts or at the ends of the edges. -/
def Slides (F : ColouredGraph C σ U → M) (G : ColouredGraph C σ U) {col col' : Fin G.numEdges → C}
    (g : ∀ e, col e ⟶ col' e) : Prop :=
  ∀ w : ∀ v, 𝟙_ C ⟶ listObj (fun a => _root_.StringNet.mixed a.2 (col a.1) (col' a.1))
      (G.halfEdges v),
    F (recolourAll G col fun v => w v ≫ listMap (fun a : Fin G.numEdges × Bool =>
      _root_.StringNet.toSource a.2 (g a.1)) _ ≫ eqToHom (halfEdges_lineObj col _)) =
    F (recolourAll G col' fun v => w v ≫ listMap (fun a : Fin G.numEdges × Bool =>
      _root_.StringNet.toTarget a.2 (g a.1)) _ ≫ eqToHom (halfEdges_lineObj col' _))

variable {F : ColouredGraph C σ U → M} {G : ColouredGraph C σ U}

/-- Identities slide. -/
theorem slides_id (col : Fin G.numEdges → C) : Slides F G fun e => 𝟙 (col e) := fun w => by
  congr 2
  funext v
  congr 2
  refine listMap_congr fun a _ => ?_
  obtain ⟨e, b⟩ := a
  cases b
  · exact rightAdjointMate_id
  · rfl

/-- Composites slide. -/
theorem Slides.comp {col col' col'' : Fin G.numEdges → C} {g : ∀ e, col e ⟶ col' e}
    {g' : ∀ e, col' e ⟶ col'' e} (h : Slides F G g) (h' : Slides F G g') :
    Slides F G fun e => g e ≫ g' e := fun w => by
  -- the second morphisms act at the ends, or the first at the starts
  let μ : ∀ a : Fin G.numEdges × Bool, _root_.StringNet.mixed a.2 (col a.1) (col'' a.1) ⟶
      _root_.StringNet.mixed a.2 (col a.1) (col' a.1)
    | (_, true) => 𝟙 _
    | (e, false) => (g' e)ᘁ
  let ν : ∀ a : Fin G.numEdges × Bool, _root_.StringNet.mixed a.2 (col a.1) (col'' a.1) ⟶
      _root_.StringNet.mixed a.2 (col' a.1) (col'' a.1)
    | (e, true) => g e
    | (_, false) => 𝟙 _
  have h1 : ∀ a, μ a ≫ _root_.StringNet.toSource a.2 (g a.1) =
      _root_.StringNet.toSource a.2 (g a.1 ≫ g' a.1)
    | (_, true) => Category.id_comp _
    | (_, false) => (comp_rightAdjointMate ..).symm
  have h2 : ∀ a, μ a ≫ _root_.StringNet.toTarget a.2 (g a.1) =
      ν a ≫ _root_.StringNet.toSource a.2 (g' a.1)
    | (_, true) => (Category.id_comp _).trans (Category.comp_id _).symm
    | (_, false) => (Category.comp_id _).trans (Category.id_comp _).symm
  have h3 : ∀ a, ν a ≫ _root_.StringNet.toTarget a.2 (g' a.1) =
      _root_.StringNet.toTarget a.2 (g a.1 ≫ g' a.1)
    | (_, true) => rfl
    | (_, false) => Category.id_comp _
  have e1 := h fun v => w v ≫ listMap μ _
  have e2 := h' fun v => w v ≫ listMap ν _
  simp only [comp_listMap_comp h1, comp_listMap_comp h2] at e1
  simp only [comp_listMap_comp h3, comp_listMap_comp fun _ => rfl] at e2
  exact e1.trans e2

variable {k : Type z} [Ring k] [Preadditive C] [Linear k C] [PivotalCategoryB C] [T2Space S]
  {W : Set S} [AddCommGroup M] [Module k M]

/-- **One morphism slides** along an edge with straight stretches everywhere. -/
theorem IsLocalIn.slides_one (hF : IsLocalIn k W F) (hW : W ⊆ U) {e : Fin G.numEdges}
    (hsource : W ∈ 𝓝[U] G.vertex (G.source e)) (htarget : W ∈ 𝓝[U] G.vertex (G.target e))
    (hs : ∀ τ ∈ Ioo (0 : ℝ) 1, ∃ (g : ℂ → S) (a b : ℝ), IsEmbeddedDisc σ W g ∧
      IsStraightStretch G.toGraphData g e a b ∧ τ ∈ Ioo a b)
    {col col' : Fin G.numEdges → C} (g : ∀ i, col i ⟶ col' i)
    (hg : ∀ i, i ≠ e → ∃ h : col i = col' i, g i = eqToHom h) : Slides F G g := fun w => by
  let mid := midEnd e col (col e) (col' e)
  have hself : ∀ b, mid (e, b) = (cond b (col e) (col' e), b) := fun b => Prod.ext (if_pos rfl) rfl
  have hne : ∀ {i}, i ≠ e → ∀ b, mid (i, b) = (col i, b) := fun h b => Prod.ext (if_neg h) rfl
  have hmix : ∀ a : Fin G.numEdges × Bool,
      _root_.StringNet.mixed a.2 (col a.1) (col' a.1) = lineLetter (mid a) := by
    rintro ⟨i, b⟩
    rcases eq_or_ne i e with rfl | hi
    · rw [hself]
      cases b <;> rfl
    · rw [hne hi, ← (hg i hi).choose]
      cases b <;> rfl
  have hS : ∀ a : Fin G.numEdges × Bool, a ≠ (e, false) →
      _root_.StringNet.signed a.2 (col a.1) = lineLetter (mid a) ∧
        HEq (_root_.StringNet.toSource a.2 (g a.1)) (𝟙 (lineLetter (mid a))) := by
    rintro ⟨i, b⟩ ha
    rcases eq_or_ne i e with rfl | hi
    · cases b
      · exact absurd rfl ha
      · rw [hself]
        exact ⟨rfl, HEq.rfl⟩
    · obtain ⟨h, hgi⟩ := hg i hi
      rw [hne hi, hgi]
      exact ⟨rfl, toSource_eqToHom_heq h b⟩
  have hT : ∀ a : Fin G.numEdges × Bool, a ≠ (e, true) →
      _root_.StringNet.signed a.2 (col' a.1) = lineLetter (mid a) ∧
        HEq (_root_.StringNet.toTarget a.2 (g a.1)) (𝟙 (lineLetter (mid a))) := by
    rintro ⟨i, b⟩ ha
    rcases eq_or_ne i e with rfl | hi
    · cases b
      · rw [hself]
        exact ⟨rfl, HEq.rfl⟩
      · exact absurd rfl ha
    · obtain ⟨h, hgi⟩ := hg i hi
      rw [hne hi, hgi]
      exact ⟨congrArg _ h.symm, toTarget_eqToHom_heq h b⟩
  have hcm : ∀ v, listObj (fun a => _root_.StringNet.mixed a.2 (col a.1) (col' a.1))
      (G.halfEdges v) = lineObj ((G.halfEdges v).map mid) := fun v =>
    listObj_map_eq (o := lineLetter) (s := mid) fun a _ => hmix a
  have hoff : ∀ {v L₁ L₂ b}, G.halfEdges v = L₁ ++ (e, b) :: L₂ → ∀ a ∈ L₁ ++ L₂, a ≠ (e, b) := by
    intro v L₁ L₂ b hL a ha h
    have hnd := G.nodup_halfEdges v
    rw [hL] at hnd
    exact (List.nodup_cons.1 (List.nodup_middle.1 hnd)).1 (h ▸ ha)
  refine hF.slide hW G hsource htarget hs (col := col) (col' := col')
    (fun i hi => (hg i hi).choose.symm) (g e) (fun v => w v ≫ eqToHom (hcm v)) _ _
    (fun v hv he => ?_) (fun v hv he => ?_) (fun v L₁ L₂ hL p p' => ?_)
    fun v L₁ L₂ hL p p' => ?_
  · have hall : ∀ a ∈ G.halfEdges v, a ≠ (e, false) := fun a ha h => hv (h ▸ ha)
    exact transport_of_heq_id (w v) (listMap_heq_id (o := lineLetter) (s := mid) fun a ha =>
      ⟨hmix a, hS a (hall a ha)⟩) (hcm v)
      (listObj_map_eq (o := lineLetter) (s := mid) fun a ha => (hS a (hall a ha)).1) _ _ _
  · have hall : ∀ a ∈ G.halfEdges v, a ≠ (e, true) := fun a ha h => hv (h ▸ ha)
    exact transport_of_heq_id (w v) (listMap_heq_id (o := lineLetter) (s := mid) fun a ha =>
      ⟨hmix a, hT a (hall a ha)⟩) (hcm v)
      (listObj_map_eq (o := lineLetter) (s := mid) fun a ha => (hT a (hall a ha)).1) _ _ _
  · exact transport_of_conj (w v) (listMap_eq_inWord (o := lineLetter) (s := mid)
      (x := (col' e, false)) (y := (col e, false)) ((g e)ᘁ) rfl rfl HEq.rfl hL
      (fun a ha => ⟨hmix a, hS a (hoff hL a ha)⟩) rfl rfl p p' (hcm v).symm
      (halfEdges_lineObj col _)) _ _
  · exact transport_of_conj (w v) (listMap_eq_inWord (o := lineLetter) (s := mid)
      (x := (col e, true)) (y := (col' e, true)) (g e) rfl rfl HEq.rfl hL
      (fun a ha => ⟨hmix a, hT a (hoff hL a ha)⟩) rfl rfl p p' (hcm v).symm
      (halfEdges_lineObj col' _)) _ _

/-- **Morphisms slide** along the edges `J`, if these have straight stretches everywhere. -/
theorem IsLocalIn.slides (hF : IsLocalIn k W F) (hW : W ⊆ U) (J : Finset (Fin G.numEdges))
    (hJ : ∀ e ∈ J, W ∈ 𝓝[U] G.vertex (G.source e) ∧ W ∈ 𝓝[U] G.vertex (G.target e) ∧
      ∀ τ ∈ Ioo (0 : ℝ) 1, ∃ (g : ℂ → S) (a b : ℝ), IsEmbeddedDisc σ W g ∧
        IsStraightStretch G.toGraphData g e a b ∧ τ ∈ Ioo a b)
    {col col' : Fin G.numEdges → C} (g : ∀ i, col i ⟶ col' i)
    (hg : ∀ i, i ∉ J → ∃ h : col i = col' i, g i = eqToHom h) : Slides F G g := by
  induction J using Finset.induction generalizing col with
  | empty =>
    obtain rfl : col = col' := funext fun i => (hg i (Finset.notMem_empty i)).choose
    obtain rfl : g = fun i => 𝟙 (col i) :=
      funext fun i => (hg i (Finset.notMem_empty i)).choose_spec
    exact slides_id col
  | @insert e J he ih =>
    have key : ∀ i, ∃ (X : C) (a : col i ⟶ X) (b : X ⟶ col' i), a ≫ b = g i ∧
        (i ≠ e → ∃ h : col i = X, a = eqToHom h) ∧ (i ∉ J → ∃ h : X = col' i, b = eqToHom h) := by
      intro i
      rcases eq_or_ne i e with rfl | hi
      · exact ⟨_, g i, 𝟙 _, Category.comp_id _, fun h => absurd rfl h, fun _ => ⟨rfl, rfl⟩⟩
      · exact ⟨_, 𝟙 _, g i, Category.id_comp _, fun _ => ⟨rfl, rfl⟩,
          fun h => hg i (by simp [hi, h])⟩
    choose X a b hab ha hb using key
    obtain ⟨h1, h2, h3⟩ := hJ e (Finset.mem_insert_self e J)
    have := (hF.slides_one hW h1 h2 h3 a ha).comp
      (ih (fun i hi => hJ i (Finset.mem_insert_of_mem hi)) b hb)
    rwa [funext hab] at this

end BordismPresentation.StringNets
