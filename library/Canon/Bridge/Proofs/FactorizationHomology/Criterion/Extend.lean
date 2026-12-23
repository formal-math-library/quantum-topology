/-
Extension of data along injective maps of simplicial sets.
-/
import Canon.Lemmas.PrOperad.CellMap.ReplaceEquivalent
import Canon.Bridge.Proofs.FactorizationHomology.Criterion.Fill

/-!
# Extension of data along injective maps

* `FactorizationHomology.Bridge.CellMap.exists_replace`: a replacement of edges on a part of a
  simplicial set extends to the whole;
* `CellMap.exists_cylinder`: data on a cylinder extend as soon as their data between the ends do.
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam

variable {k : Type w} [CommRing k]

theorem cell_heq_of_app {X Y : PrOp.Fam.{w} k} {f f' g g' : X ⟶ Y} (hf : f = f') (hg : g = g')
    {a : f ⟶ g} {b : f' ⟶ g'} (h : ∀ x, cellApp a x ≍ cellApp b x) : a ≍ b := by
  subst hf hg
  exact heq_of_eq (cell_ext fun x => eq_of_heq (h x))

namespace CellMap

variable {X Y Z : SSet.{w + 2}}

theorem tri_trivial_sides_aux {A B C : PrOp.Fam.{w} k} {f f' : A ⟶ B} {g g' : B ⟶ C}
    {e e' : A ⟶ C} (a : e ⟶ f ≫ g) {η₀₁ : f' ⟶ f} {η₁₂ : g' ⟶ g} (θ : e' ⟶ e)
    (h₀₁ : ∃ h, η₀₁ = eqToHom h) (h₁₂ : ∃ h, η₁₂ = eqToHom h) :
    (⟨A, B, C, f', g', e', θ ≫ a ≫ hcomp (Groupoid.inv η₀₁) (Groupoid.inv η₁₂)⟩ : Tri k) =
      ⟨A, B, C, f, g, e', θ ≫ a⟩ := by
  obtain ⟨rfl, rfl⟩ := h₀₁
  obtain ⟨rfl, rfl⟩ := h₁₂
  refine congrArg (fun q => Tri.mk A B C f' g' e' q) ?_
  rw [inv_eqToHom, inv_eqToHom]
  exact congrArg (θ ≫ ·) ((congrArg (a ≫ ·) (hcomp_id f' g')).trans (Category.comp_id _))

variable (j : Y ⟶ X) (D : CellMap k X)
  (g : ∀ {a b : Y _⦋0⦌}, SSet.Edge a b → ((D.comap j).obj a ⟶ (D.comap j).obj b))
  (η : ∀ {a b : Y _⦋0⦌} (e : SSet.Edge a b), g e ⟶ (D.comap j).map e)

/-- The replacement prescribed on the image of `j`. -/
def IsPrescribed {a b : X _⦋0⦌} (e : SSet.Edge a b) (r : D.Replacement e) : Prop :=
  ∃ (a' b' : Y _⦋0⦌) (e' : SSet.Edge a' b'), j.app _ a' = a ∧ j.app _ b' = b ∧
    j.app (op ⦋1⦌) e'.edge = e.edge ∧ r ≍ (⟨g e', η e'⟩ : D.Replacement (e'.map j))

open Classical in
/-- The prescribed replacement, extended by none. -/
def extendReplacement {a b : X _⦋0⦌} (e : SSet.Edge a b) : D.Replacement e :=
  if h : ∃ r, D.IsPrescribed j g η e r then h.choose else ⟨D.map e, eqToHom rfl⟩

variable (hj₀ : Function.Injective (j.app (op ⦋0⦌)))
  (hj₁ : Function.Injective (j.app (op ⦋1⦌)))

include hj₀ hj₁ in
theorem extendReplacement_map {a b : Y _⦋0⦌} (e : SSet.Edge a b) :
    D.extendReplacement j g η (e.map j) = ⟨g e, η e⟩ := by
  have h : ∃ r, D.IsPrescribed j g η (e.map j) r :=
    ⟨⟨g e, η e⟩, a, b, e, rfl, rfl, rfl, HEq.rfl⟩
  unfold extendReplacement
  rw [dif_pos h]
  obtain ⟨a', b', e', ha, hb, he, hr⟩ := h.choose_spec
  obtain rfl := hj₀ ha
  obtain rfl := hj₀ hb
  obtain rfl : e' = e := SSet.Edge.ext (hj₁ he)
  exact eq_of_heq hr

variable (g_id : ∀ a : Y _⦋0⦌, g (SSet.Edge.id a) = 𝟙 ((D.comap j).obj a))
  (η_id : ∀ a : Y _⦋0⦌,
    η (SSet.Edge.id a) = eqToHom ((g_id a).trans ((D.comap j).map_id a).symm))

include hj₀ hj₁ η_id in
theorem isTrivial_extendReplacement_id (a : X _⦋0⦌) :
    (D.extendReplacement j g η (SSet.Edge.id a)).IsTrivial := by
  by_cases h : ∃ r, D.IsPrescribed j g η (SSet.Edge.id a) r
  · unfold extendReplacement
    rw [dif_pos h]
    obtain ⟨a', b', e', ha, hb, he, hr⟩ := h.choose_spec
    subst ha
    obtain rfl := hj₀ hb
    obtain rfl : e' = SSet.Edge.id b' := SSet.Edge.ext (hj₁ (he.trans
      ((congrArg SSet.Edge.edge (SSet.Edge.map_id b' j)).symm.trans rfl)))
    exact Replacement.IsTrivial.of_heq (SSet.Edge.map_id b' j).symm hr ⟨_, η_id b'⟩
  · unfold extendReplacement
    rw [dif_neg h]
    exact ⟨rfl, rfl⟩

theorem isTrivial_extendReplacement {a b : X _⦋0⦌} (e : SSet.Edge a b)
    (hS : ∀ {a' b' : Y _⦋0⦌} (e' : SSet.Edge a' b'), j.app (op ⦋1⦌) e'.edge = e.edge →
      ∃ h, η e' = eqToHom h) :
    (D.extendReplacement j g η e).IsTrivial := by
  by_cases h : ∃ r, D.IsPrescribed j g η e r
  · unfold extendReplacement
    rw [dif_pos h]
    obtain ⟨a', b', e', ha, hb, he, hr⟩ := h.choose_spec
    subst ha hb
    exact Replacement.IsTrivial.of_heq (SSet.Edge.ext he.symm) hr (hS e' he)
  · unfold extendReplacement
    rw [dif_neg h]
    exact ⟨rfl, rfl⟩

include hj₀ hj₁ in
/-- A replacement on a part extends to the whole. -/
theorem exists_replace {D₀ : CellMap k Y} (hD : D.comap j = D₀)
    (g : ∀ {a b : Y _⦋0⦌}, SSet.Edge a b → (D₀.obj a ⟶ D₀.obj b))
    (η : ∀ {a b : Y _⦋0⦌} (e : SSet.Edge a b), g e ⟶ D₀.map e)
    (g_id : ∀ a : Y _⦋0⦌, g (SSet.Edge.id a) = 𝟙 (D₀.obj a))
    (η_id : ∀ a : Y _⦋0⦌, η (SSet.Edge.id a) = eqToHom ((g_id a).trans (D₀.map_id a).symm)) :
    ∃ D' : CellMap k X, D'.comap j = D₀.replace g η g_id η_id ∧ (D.IsUnary → D'.IsUnary) ∧
      (∀ {Z : SSet.{w + 2}} (f : Z ⟶ X), (∀ {a b : Y _⦋0⦌} (e : SSet.Edge a b),
        (∃ z, f.app (op ⦋1⦌) z = j.app (op ⦋1⦌) e.edge) → ∃ h, η e = eqToHom h) →
        D'.comap f = D.comap f) ∧
      ∀ {a c : X _⦋0⦌} (e₀₂ : SSet.Edge a c),
        ∃ (m : D.obj a ⟶ D.obj c) (θ : m ⟶ D.map e₀₂), ∀ {b : X _⦋0⦌} {e₀₁ : SSet.Edge a b}
          {e₁₂ : SSet.Edge b c} (t : SSet.Edge.CompStruct e₀₁ e₁₂ e₀₂),
          (∀ {a' b' : Y _⦋0⦌} (e : SSet.Edge a' b'), j.app (op ⦋1⦌) e.edge = e₀₁.edge →
            ∃ h, η e = eqToHom h) →
          (∀ {a' b' : Y _⦋0⦌} (e : SSet.Edge a' b'), j.app (op ⦋1⦌) e.edge = e₁₂.edge →
            ∃ h, η e = eqToHom h) →
          D'.tri t = ⟨D.obj a, D.obj b, D.obj c, D.map e₀₁, D.map e₁₂, m, θ ≫ D.cell t⟩ := by
  subst hD
  have hid : ∀ a, (D.extendReplacement j g η (SSet.Edge.id a)).IsTrivial :=
    D.isTrivial_extendReplacement_id j g η hj₀ hj₁ g_id η_id
  refine ⟨D.replace (fun e => (D.extendReplacement j g η e).1)
    (fun e => (D.extendReplacement j g η e).2)
    (fun a => (hid a).1.trans (D.map_id a)) (fun a => (hid a).2), ?_, ?_, ?_,
    fun e₀₂ => ⟨_, (D.extendReplacement j g η e₀₂).2, fun t h₀ h₁ => tri_trivial_sides_aux _ _
      (D.isTrivial_extendReplacement j g η _ h₀) (D.isTrivial_extendReplacement j g η _ h₁)⟩⟩
  · refine ext_of_tri fun {a b c e₀₁ e₁₂ e₀₂} t => ?_
    have key := congr (congr (congrArg (fun (r₀₁ : D.Replacement (e₀₁.map j))
        (r₁₂ : D.Replacement (e₁₂.map j)) (r₀₂ : D.Replacement (e₀₂.map j)) =>
        (⟨_, _, _, r₀₁.1, r₁₂.1, r₀₂.1, r₀₂.2 ≫ D.cell (t.map j) ≫
          hcomp (Groupoid.inv r₀₁.2) (Groupoid.inv r₁₂.2)⟩ : Tri k))
      (D.extendReplacement_map j g η hj₀ hj₁ e₀₁))
      (D.extendReplacement_map j g η hj₀ hj₁ e₁₂))
      (D.extendReplacement_map j g η hj₀ hj₁ e₀₂)
    exact key
  · exact fun hu => ⟨hu.card_obj, fun e i =>
      IsUnaryHom.of_hom (D.extendReplacement j g η e).2 (hu.index_map e) i⟩
  · intro Z f hf
    refine ext_of_tri fun t => ?_
    exact tri_trivial_aux (D.cell (t.map f))
      (D.isTrivial_extendReplacement j g η _ fun e' he => hf e' ⟨_, he.symm⟩)
      (D.isTrivial_extendReplacement j g η _ fun e' he => hf e' ⟨_, he.symm⟩)
      (D.isTrivial_extendReplacement j g η _ fun e' he => hf e' ⟨_, he.symm⟩)

/-! ### Cylinders -/

theorem toCellMap_heq {D D' : Fin 2 → CellMap k Y} (h : D = D') {τ : Transf D} {τ' : Transf D'}
    (hτ : τ ≍ τ') : τ.toCellMap = τ'.toCellMap := by
  subst h
  rw [eq_of_heq hτ]

theorem crossIso_of_eq (G : CellMap k (Y ⊗ Δ[1])) {a b : Y _⦋0⦌} {ε ε' : Fin 2} (h : ε ≤ ε')
    (hεε : ε = ε') (e : SSet.Edge a b) : ∃ he, G.crossIso h e = eqToHom he := by
  subst hεε
  exact G.crossIso_self ε h e

theorem injective_whiskerRight {j : Y ⟶ X} {n : SimplexCategoryᵒᵖ}
    (hj : Function.Injective (j.app n)) : Function.Injective ((j ▷ Δ[1]).app n) :=
  fun _ _ hv => Prod.ext (hj (congrArg (fun q : (X ⊗ Δ[1]).obj n => q.1) hv))
    (congrArg (fun q : (X ⊗ Δ[1]).obj n => q.2) hv :)

theorem inv_comp_heq_inv_comp {A B A' B' : PrOp.Fam.{w} k} (hA : A' = A) (hB : B' = B)
    {h p q g : A ⟶ B} {g' p' q' : A' ⟶ B'} (hg : g' ≍ g) (hp : p' ≍ p) (hq : q' ≍ q) (θ : g ⟶ h)
    (u : h ⟶ p) (d : h ⟶ q) {U : g' ⟶ p'} {V : g' ⟶ q'} (hU : U ≍ θ ≫ u) (hV : V ≍ θ ≫ d) :
    Groupoid.inv U ≫ V ≍ Groupoid.inv u ≫ d := by
  subst hA hB
  obtain rfl := eq_of_heq hg
  obtain rfl := eq_of_heq hp
  obtain rfl := eq_of_heq hq
  obtain rfl := eq_of_heq hU
  obtain rfl := eq_of_heq hV
  refine heq_of_eq ?_
  rw [← cancel_epi (θ ≫ u), ← Category.assoc, Groupoid.comp_inv, Category.id_comp, Category.assoc,
    ← Category.assoc u, Groupoid.comp_inv, Category.id_comp]

/-- The vertical edge of a cylinder over a vertex reads trivially. -/
theorem upIso_id (G : CellMap k (Y ⊗ Δ[1])) (a : Y _⦋0⦌) :
    ∃ he, G.upIso (SSet.Edge.id a) = eqToHom he := by
  have hu : (G.tri (SSet.Edge.CompStruct.compId (slant (SSet.Edge.id a)))).IsUnit :=
    (Tri.isUnit_mk_iff _).2 (G.cell_compId _)
  have hs : (cylTri (SSet.Edge.CompStruct.idComp (SSet.Edge.id a))
      (show (0 : Fin 2) ≤ 1 by decide) (show (1 : Fin 2) ≤ 1 by decide)).simplex =
      (SSet.Edge.CompStruct.compId (slant (SSet.Edge.id a))).simplex :=
    Prod.ext (SSet.σ_comp_σ_apply (i := (0 : Fin 1)) (j := 0) le_rfl a)
      (SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)
  have e : G.map (slant (SSet.Edge.id a)) =
      G.map (slant (SSet.Edge.id a)) ≫ G.map ((SSet.Edge.id a).map (endAt Y 1)) :=
    ((congrArg (G.map (slant (SSet.Edge.id a)) ≫ ·) (G.map_eq_id _
      (congrArg SSet.Edge.edge (SSet.Edge.map_id a (endAt Y 1))))).trans (Category.comp_id _)).symm
  exact ⟨e, G.cell_eq_eqToHom_of_simplex _ _ hs hu e⟩

/-- The data between the ends of the data of a transformation are that transformation. -/
theorem transf_toCellMap {D : Fin 2 → CellMap k X} (τ : Transf D) : τ.toCellMap.transf ≍ τ := by
  refine Transf.heq_of_app (funext τ.comap_endAt_toCellMap) (fun a => ?_) fun {a b} e => ?_
  · refine heq_of_eq ?_
    exact (congrArg (τ.app a ≫ ·) ((D 1).map_id a)).trans (Category.comp_id _)
  · have h : ∀ {A B C E : PrOp.Fam.{w} k} {L : A ⟶ C} {L' : B ⟶ E} {M : C ⟶ E} {N : A ⟶ B}
        {i : C ⟶ C} {j : E ⟶ E} (_ : i = 𝟙 C) (_ : j = 𝟙 E) {u : M ⟶ i ≫ M} {d : M ⟶ M ≫ j}
        (_ : ∃ h, u = eqToHom h) (_ : ∃ h, d = eqToHom h) (n : L ≫ M ⟶ N ≫ L')
        {U : L ≫ M ⟶ (L ≫ i) ≫ M} {V : L ≫ M ⟶ N ≫ (L' ≫ j)}
        (_ : U ≍ PrOp.Fam.whiskerLeft L u)
        (_ : V ≍ PrOp.Fam.whiskerLeft L d ≫ PrOp.Fam.whiskerRight n j),
        Groupoid.inv U ≫ V ≍ n := by
      intro A B C E L L' M N i j hi hj u d hu hd n U V hU hV
      subst hi hj
      obtain ⟨e₁, rfl⟩ := hu
      obtain ⟨e₂, rfl⟩ := hd
      rw [whiskerLeft_eqToHom] at hU hV
      have hn : PrOp.Fam.whiskerRight n (𝟙 E) ≍ n :=
        cell_heq_of_app (Category.comp_id _) (Category.comp_id _) fun x => by
          rw [cellApp_whiskerRight]
          rfl
      refine HEq.trans ?_ hn
      have hU' : U = eqToHom (by simp) := by
        refine eq_of_heq (hU.trans ?_)
        exact eqToHom_heq_eqToHom _ _ rfl
      rw [hU', inv_eqToHom]
      exact (eqToHom_comp_heq _ _).trans (hV.trans (eqToHom_comp_heq _ _))
    exact h ((D 1).map_id a) ((D 1).map_id b) ⟨_, (D 1).cell_idComp e⟩ ⟨_, (D 1).cell_compId e⟩
      (τ.nat e) HEq.rfl HEq.rfl

/-- Data on a cylinder extend when their data between the ends extend. -/
theorem exists_cylinder (j : Y ⟶ X) (hj₀ : Function.Injective (j.app (op ⦋0⦌)))
    (hj₁ : Function.Injective (j.app (op ⦋1⦌))) (G : CellMap k (Y ⊗ Δ[1]))
    {D : Fin 2 → CellMap k X} (hD : ∀ ε, (D ε).IsUnary)
    (hends : ∀ ε, (D ε).comap j = G.comap (endAt Y ε)) (τ : Transf D)
    (hτ : ∀ a, IsUnaryHom (τ.app a)) (h : τ.comap j ≍ G.transf) :
    ∃ G' : CellMap k (X ⊗ Δ[1]), G'.IsUnary ∧ G'.comap (j ▷ Δ[1]) = G ∧
      (∀ ε, G'.comap (endAt X ε) = D ε) ∧ G'.transf ≍ τ := by
  have hbase : τ.toCellMap.comap (j ▷ Δ[1]) = G.transf.toCellMap :=
    (τ.toCellMap_comap j).trans (toCellMap_heq (funext hends) h)
  obtain ⟨G', hG', hu, hS, htri⟩ := τ.toCellMap.exists_replace (j ▷ Δ[1])
    (injective_whiskerRight hj₀) (injective_whiskerRight hj₁) hbase
    (fun e => G.map (cylEdge (pos_le_pos e) (e.map (fst Y Δ[1]))))
    (fun e => G.crossIso (pos_le_pos e) (e.map (fst Y Δ[1]))) G.crossMap_id G.crossIso_id
  have hT : τ.toCellMap.IsUnary := by
    refine ⟨fun v => (hD _).card_obj _, fun {v v'} e i => ?_⟩
    obtain ⟨a, ε, rfl⟩ := exists_endAt_eq v
    obtain ⟨b, ε', rfl⟩ := exists_endAt_eq v'
    rcases fin_two_cases ε with rfl | rfl <;> rcases fin_two_cases ε' with rfl | rfl
    · exact (hD 0).index_map _ i
    · exact IsUnaryHom.comp (hτ a) ((hD 1).index_map (e.map (fst X Δ[1]))) i
    · exact absurd (pos_le_pos e) (show ¬(1 : Fin 2) ≤ 0 by decide)
    · exact (hD 1).index_map _ i
  have hend : ∀ (ε : Fin 2) {v v' : (Y ⊗ Δ[1]) _⦋0⦌} (e : SSet.Edge v v'),
      (∃ z, (endAt X ε).app (op ⦋1⦌) z = (j ▷ Δ[1]).app (op ⦋1⦌) e.edge) →
      ∃ h, G.crossIso (pos_le_pos e) (e.map (fst Y Δ[1])) = eqToHom h := by
    intro ε v v' e ⟨z, hz⟩
    have hc : ∀ l : Fin 2, e.edge.2 l = ε := fun l =>
      congrArg (fun s : (X ⊗ Δ[1]).obj (op ⦋1⦌) => s.2 l) hz.symm
    exact G.crossIso_of_eq _ (((congrArg pos e.src_eq).symm.trans (hc 0)).trans
      ((hc 1).symm.trans (congrArg pos e.tgt_eq))) _
  have hvert : ∀ (a : X _⦋0⦌) {v v' : (Y ⊗ Δ[1]) _⦋0⦌} (e : SSet.Edge v v'),
      (j ▷ Δ[1]).app (op ⦋1⦌) e.edge = (slant (SSet.Edge.id a)).edge →
      ∃ h, G.crossIso (pos_le_pos e) (e.map (fst Y Δ[1])) = eqToHom h := by
    intro a v v' e he
    obtain ⟨b, ε, rfl⟩ := exists_endAt_eq v
    obtain ⟨b', ε', rfl⟩ := exists_endAt_eq v'
    obtain rfl : ε = 0 := ((congrArg pos e.src_eq).symm.trans
      (congrArg (fun s : (X ⊗ Δ[1]).obj (op ⦋1⦌) => s.2 0) he))
    obtain rfl : ε' = 1 := ((congrArg pos e.tgt_eq).symm.trans
      (congrArg (fun s : (X ⊗ Δ[1]).obj (op ⦋1⦌) => s.2 1) he))
    have h₁ : j.app (op ⦋1⦌) e.edge.1 = X.σ 0 a :=
      congrArg (fun s : (X ⊗ Δ[1]).obj (op ⦋1⦌) => s.1) he
    have ha : j.app (op ⦋0⦌) b = a := by
      refine (congrArg (fun s : (Y ⊗ Δ[1]).obj (op ⦋0⦌) => j.app (op ⦋0⦌) s.1) e.src_eq).symm.trans
        ((SSet.δ_naturality_apply j 1 e.edge.1).trans ((congrArg (X.δ 1) h₁).trans ?_))
      exact SSet.δ_comp_σ_succ_apply (0 : Fin 1) a
    have h₂ : e.edge.1 = Y.σ 0 b :=
      hj₁ (h₁.trans ((congrArg (X.σ 0) ha.symm).trans (SSet.σ_naturality_apply j 0 b).symm))
    obtain rfl : b' = b := by
      refine (congrArg (fun s : (Y ⊗ Δ[1]).obj (op ⦋0⦌) => s.1) e.tgt_eq).symm.trans
        ((congrArg (Y.δ 0) h₂).trans ?_)
      exact SSet.δ_comp_σ_self_apply (0 : Fin 1) b
    rw [show e.map (fst Y Δ[1]) = SSet.Edge.id _ from SSet.Edge.ext h₂]
    exact G.upIso_id _
  refine ⟨G', hu hT, hG'.trans G.toCellMap_transf, fun ε =>
    (hS _ (hend ε)).trans (τ.comap_endAt_toCellMap ε), ?_⟩
  have happ : ∀ a, G'.transf.app a ≍ τ.toCellMap.transf.app a := fun a => by
    obtain ⟨m, θ, hm⟩ := htri (slant (SSet.Edge.id a))
    exact congr_arg_heq Tri.hom₀₁ (hm (SSet.Edge.CompStruct.compId (slant (SSet.Edge.id a)))
      (hvert a) fun e he => hend 1 e ⟨_, (congrArg SSet.Edge.edge
        (SSet.Edge.map_id a (endAt X 1))).trans he.symm⟩)
  refine HEq.trans (Transf.heq_of_app (funext fun ε => (hS _ (hend ε))) happ
    fun {a b} e => ?_) (transf_toCellMap τ)
  obtain ⟨m, θ, hm⟩ := htri (slant e)
  have hu' := hm (cylTri (SSet.Edge.CompStruct.idComp e) (show (0 : Fin 2) ≤ 1 by decide)
    (show (1 : Fin 2) ≤ 1 by decide)) (hvert a) fun e' he => hend 1 e' ⟨_, he.symm⟩
  have hd' := hm (cylTri (SSet.Edge.CompStruct.compId e) (show (0 : Fin 2) ≤ 0 by decide)
    (show (0 : Fin 2) ≤ 1 by decide)) (fun e' he => hend 0 e' ⟨_, he.symm⟩) (hvert b)
  have hp := congr_arg_heq (fun T : Tri k => T.hom₀₁ ≫ T.hom₁₂) hu'
  have hq := congr_arg_heq (fun T : Tri k => T.hom₀₁ ≫ T.hom₁₂) hd'
  have hU : G'.upIso e ≍ θ ≫ τ.toCellMap.upIso e := congr_arg_heq Tri.cell hu'
  have hV : G'.downIso e ≍ θ ≫ τ.toCellMap.downIso e := congr_arg_heq Tri.cell hd'
  exact inv_comp_heq_inv_comp (congrArg Tri.pt₀ hu') (congrArg Tri.pt₂ hu')
    (congr_arg_heq Tri.hom₀₂ hu') hp hq θ (τ.toCellMap.upIso e) (τ.toCellMap.downIso e) hU hV

end CellMap

end FactorizationHomology.Bridge

end
