import Canon.Lemmas.ChainFactorization.ColourWords
import Canon.Lemmas.ChainFactorization.SmashEdges
import Canon.Lemmas.InfinityCat.LocalObjects.UnderArrows

/-!
# Actions on an algebra in a join-semilattice

Let `B` be an algebra in a join-semilattice `L` and `a : L → L` monotone with `a b ≤ b`.  The
algebra `a B` acts on `B`, because `a b ⊔ b ≤ b`.  So there are actions on `B` with many algebras,
the greatest being `B` itself.

## Main definitions and results

* `ChainFactorization.moduleBifunctors o q B`: the bifunctors that are `B` at the module colour.
* `ChainFactorization.levelBifunctor a ha B`: the action of `a B` on `B`.
* `ChainFactorization.wordValue_le_of_mem`: `B` is the greatest algebra that acts on `B`.
-/

universe u

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite Simplicial
  SSet InfinityCat

noncomputable section

namespace ChainFactorization

section General

variable {O V : SSet.{u}} (o : O ⟶ NFin.{u}) (q : V ⟶ NFin.{u}) (B : O ⟶ V)

/-- The inclusion of an operad at the module colour. -/
abbrev colourInclusion (O : SSet.{u}) : O ⟶ nerve ModuleWord.{u} ⊗ O :=
  lift (SSet.const (nerveEquiv.symm ModuleWord.module)) (𝟙 O)

/-- The bifunctors from `LM` and `o` to `q` that are `B` at the module colour. -/
abbrev moduleBifunctors : ((ihom (nerve ModuleWord.{u} ⊗ O)).obj V).Subcomplex :=
  fibre ((ihom (nerve ModuleWord.{u} ⊗ O)).map q)
      (homVertexEquiv _ NFin.{u} (smashProj ModuleWord.proj o)) ⊓
    InfinityCat.fullSubcomplex ((ihom (nerve ModuleWord.{u} ⊗ O)).obj V)
      {x | ∀ e e', IsInertEdgeOver ModuleWord.proj e → IsInertEdgeOver o e' →
        IsInertEdgeOver q
          (((homVertexEquiv (nerve ModuleWord.{u} ⊗ O) V).symm x).app _ (e, e'))} ⊓
    fibre ((MonoidalClosed.pre (colourInclusion O)).app V) (homVertexEquiv _ V B)

variable {o q B}

/-- At the module colour the smash product is the projection. -/
theorem colourInclusion_comp_smashProj :
    colourInclusion O ≫ smashProj ModuleWord.proj o = o := by
  have hh : ∀ {m m' n n' : ℕ} (hm : m' = m) (hn : n' = n) (g : Fin m' → Option (Fin n'))
      (f : Fin m → Option (Fin n)),
      (∀ i, g i = (f (Fin.cast hm i)).map (Fin.cast hn.symm)) → HEq g f := by
    intro m m' n n' hm hn g f h
    subst hm
    subst hn
    refine heq_of_eq (funext fun i => (h i).trans ?_)
    change Option.map (fun j => j) (f i) = f i
    cases f i <;> rfl
  let S : ∀ X Y : FinPtd.{u}, (Fin X.card → Option (Fin Y.card)) →
      Fin (1 * X.card) → Option (Fin (1 * Y.card)) := fun X Y φ =>
    FinPtd.smash.map ((𝟙 (FinPtd.of 1 : FinPtd.{u}), φ) :
      ((FinPtd.of 1 : FinPtd.{u}), X) ⟶ ((FinPtd.of 1 : FinPtd.{u}), Y))
  have hS : ∀ (X Y : FinPtd.{u}) (v : Option (Fin Y.card)) (i : Fin (1 * X.card)),
      S X Y (fun _ => v) i = v.map fun b =>
        (@finProdFinEquiv 1 Y.card) (((@finProdFinEquiv 1 X.card).symm i).1, b) := by
    intro X Y v i
    cases v <;> rfl
  have hb : ∀ (n : ℕ) (c : Fin 1) (b : Fin n),
      ((finProdFinEquiv (c, b) : Fin (1 * n)) : ℕ) = b := by
    intro n c b
    obtain rfl : c = 0 := Subsingleton.elim _ _
    simp [finProdFinEquiv]
  have hS' : ∀ (X Y : FinPtd.{u}) (φ : Fin X.card → Option (Fin Y.card)) (i : Fin (1 * X.card)),
      S X Y φ i = (φ (Fin.cast (Nat.one_mul X.card) i)).map
        (Fin.cast (Nat.one_mul Y.card).symm) := by
    intro X Y φ i
    have e : ((@finProdFinEquiv 1 X.card).symm i).2 = Fin.cast (Nat.one_mul X.card) i :=
      Fin.ext (Nat.mod_eq_of_lt (lt_of_lt_of_eq i.2 (Nat.one_mul X.card)))
    refine (hS X Y (φ ((@finProdFinEquiv 1 X.card).symm i).2) i).trans ?_
    rw [e]
    exact congrArg (fun g => Option.map g (φ (Fin.cast (Nat.one_mul X.card) i)))
      (funext fun b => Fin.ext (hb _ _ b))
  have key : ∀ (n : ℕ) (G : ComposableArrows FinPtd.{u} n),
      Functor.prod' ((Functor.const (Fin (n + 1))).obj (FinPtd.of 1 : FinPtd.{u})) G ⋙
        FinPtd.smash = G := fun n G =>
    Functor.hext (fun X => congrArg FinPtd.of (Nat.one_mul (G.obj X).card)) fun X Y f =>
      hh (Nat.one_mul (G.obj X).card) (Nat.one_mul (G.obj Y).card)
        (S (G.obj X) (G.obj Y) (G.map f)) (G.map f) (hS' (G.obj X) (G.obj Y) (G.map f))
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  have h := key d.unop.len (o.app d x)
  exact h

/-- The vertices of `moduleBifunctors`. -/
theorem mem_moduleBifunctors_iff (G : nerve ModuleWord.{u} ⊗ O ⟶ V) :
    homVertexEquiv _ V G ∈ (moduleBifunctors o q B).obj _ ↔
      G ≫ q = smashProj ModuleWord.proj o ∧
        (∀ e e', IsInertEdgeOver ModuleWord.proj e → IsInertEdgeOver o e' →
          IsInertEdgeOver q (G.app _ (e, e'))) ∧ colourInclusion O ≫ G = B := by
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩
    refine ⟨(homVertexEquiv _ _).injective ((vertex_mem_fibre_iff _ _ _).1 h₁), ?_,
      (homVertexEquiv _ _).injective ((vertex_mem_fibre_iff _ _ _).1 h₃)⟩
    have := (vertex_mem_fullSubcomplex_iff _).1 h₂
    rwa [Set.mem_ofPred_eq, Equiv.symm_apply_apply] at this
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨⟨(vertex_mem_fibre_iff _ _ _).2 (congrArg (homVertexEquiv _ _) h₁),
      (vertex_mem_fullSubcomplex_iff _).2 ?_⟩,
      (vertex_mem_fibre_iff _ _ _).2 (congrArg (homVertexEquiv _ _) h₃)⟩
    rwa [Set.mem_ofPred_eq, Equiv.symm_apply_apply]

end General

variable {O : SSet.{u}} {o : O ⟶ NFin.{u}} {L : Type u} [SemilatticeSup L] [OrderBot L]
  (a : L →o L) (ha : ∀ b, a b ≤ b) (B : O ⟶ nerve (JoinFam L))

omit [SemilatticeSup L] in
/-- The values of a family under a monotone map. -/
theorem memOr_mapMonotone {L' : Type u} [Preorder L] [Preorder L'] (φ : L →o L') (U : JoinFam L)
    (c : L) (c' : L') {n : ℕ} (h : n < U.card) :
    JoinFam.memOr ((JoinFam.mapMonotone φ).obj U) c' n = φ (JoinFam.memOr U c n) :=
  (dif_pos h).trans (congrArg φ (dif_pos h : JoinFam.memOr U c n = U.mem ⟨n, h⟩).symm)

/-- An element with the smaller one that `a` gives. -/
def levelPair : L →o BelowPair L :=
  ⟨fun b => ⟨(a b, b), ha b⟩, fun _ _ h => ⟨a.monotone h, h⟩⟩

/-- The action of `a B` on `B`. -/
def levelBifunctor : nerve ModuleWord.{u} ⊗ O ⟶ nerve (JoinFam L) :=
  nerve ModuleWord.{u} ◁ (B ≫ nerveMap (JoinFam.mapMonotone (levelPair a ha))) ≫
    letterTensorMap ModuleFamily.IsWord.ι L

variable {B}

/-- The values of the action of `a B` on `B`: the elements `b` of `B` at the module colour and `a b`
at the algebra colour. -/
theorem wordValue_levelBifunctor (hB : B ≫ JoinFam.proj L = o) (w : ModuleWord.{u}) (t : O _⦋0⦌)
    (i : Fin w.obj.card) (x : Fin (nerveEquiv (o.app (op ⦋0⦌) t)).card) :
    (w.obj.IsModuleAt i → wordValue (levelBifunctor a ha B) w t i x =
      JoinFam.memOr (JoinFam.vertexFam (B.app _ t)) ⊥ x) ∧
    (¬ w.obj.IsModuleAt i → wordValue (levelBifunctor a ha B) w t i x =
      a (JoinFam.memOr (JoinFam.vertexFam (B.app _ t)) ⊥ x)) := by
  have hc : (JoinFam.vertexFam (B.app _ t)).card = (nerveEquiv (o.app (op ⦋0⦌) t)).card :=
    congrArg (fun φ : O ⟶ NFin.{u} => (nerveEquiv (φ.app _ t)).card) hB
  have h := wordValue_letterTensor (ι := ModuleFamily.IsWord.ι)
    (B ≫ nerveMap (JoinFam.mapMonotone (levelPair a ha))) w t i hc x
  have hm : ∀ φ : L →o L, JoinFam.memOr (JoinFam.vertexFam
      ((B ≫ nerveMap (JoinFam.mapMonotone φ)).app _ t)) ⊥ x =
        φ (JoinFam.memOr (JoinFam.vertexFam (B.app _ t)) ⊥ x) := fun φ =>
    memOr_mapMonotone φ _ _ _ (lt_of_lt_of_eq x.2 hc.symm)
  exact ⟨fun hi => (h.1 hi).trans (hm OrderHom.id), fun hi => (h.2 hi).trans (hm a)⟩

/-- The action of `a B` on `B` is a bifunctor that is `B` at the module colour. -/
theorem levelBifunctor_mem (hB : IsOperadMap o (JoinFam.proj L) B) :
    homVertexEquiv _ _ (levelBifunctor a ha B) ∈ (moduleBifunctors o (JoinFam.proj L) B).obj _ := by
  have hG : levelBifunctor a ha B ≫ JoinFam.proj L = smashProj ModuleWord.proj o := by
    rw [← hB.1]
    rfl
  refine (mem_moduleBifunctors_iff _).2 ⟨hG, fun e e' he he' => ⟨?_, ?_⟩, ?_⟩
  · exact (congrArg (fun φ : nerve ModuleWord.{u} ⊗ O ⟶ NFin.{u} =>
      NFin.IsInertEdge (φ.app _ (e, e'))) hG).mpr
        (FieldTheoryResults.DefectTriple.isInertEdge_smashProj _ _ e e' he.1 he'.1)
  · obtain ⟨w, w', f, rfl⟩ := ComposableArrows.mk₁_surjective e
    obtain ⟨U, U', g, hg⟩ := ComposableArrows.mk₁_surjective (B.app (op ⦋1⦌) e')
    have hc : IsCoCartesianEdge (JoinFam.proj L) (B.app (op ⦋1⦌) e') := (hB.2 _ he').2
    rw [hg] at hc
    have hi : FinPtd.IsInert ((JoinFam.index L).map g) := by
      have h := (hB.2 _ he').1
      rw [hg] at h
      exact (congrArg NFin.IsInertEdge (nerveMap_app_mk₁ (F := JoinFam.index L) g)).mp h
    have hv : (levelBifunctor a ha B).app (op ⦋1⦌) (ComposableArrows.mk₁ f, e') =
        ComposableArrows.mk₁ ((letterTensor L).map
            ((f.hom, (JoinFam.mapMonotone (levelPair a ha)).map g) :
          (w.obj, (JoinFam.mapMonotone (levelPair a ha)).obj U) ⟶
            (w'.obj, (JoinFam.mapMonotone (levelPair a ha)).obj U'))) := by
      refine Eq.trans ?_ (letterTensorMap_app ModuleFamily.IsWord.ι f _)
      refine congrArg (fun z => (letterTensorMap ModuleFamily.IsWord.ι L).app (op ⦋1⦌)
        (ComposableArrows.mk₁ f, z)) ?_
      exact (congrArg _ hg).trans (nerveMap_app_mk₁ (F := JoinFam.mapMonotone (levelPair a ha)) g)
    rw [hv]
    refine isCoCartesianEdge_letterTensor f.hom _ (fun b => ?_) (fun y l hl => ?_)
      fun _ => le_of_isCoCartesianEdge_mk₁ g hc
    · have hf := he.1
      rw [show ModuleWord.proj.app (op ⦋1⦌) (ComposableArrows.mk₁ f) = _ from nerveMap_app_mk₁
        (F := ModuleFamily.IsWord.ι ⋙ ModuleFamily.indexFunctor) f] at hf
      obtain ⟨c, hc, hu⟩ := (show FinPtd.IsInert (ModuleFamily.indexFunctor.map f.hom) from hf) b
      refine ⟨c, hc, fun h => ?_, fun h => h.map f.hom hc⟩
      obtain ⟨c', hc', e⟩ := h.exists_preimage f.hom
      exact hu c' e ▸ hc'
    · obtain ⟨x, hx, hu⟩ := hi y
      refine (a.monotone (le_of_isCoCartesianEdge_mk₁ g hc y (U.mem x) fun x' hx' => ?_)).trans
        (hl x hx)
      rw [hu x' hx']
  · refine JoinFam.hom_ext ?_ fun v => ?_
    · rw [Category.assoc, hG, hB.1, colourInclusion_comp_smashProj]
    · change (levelBifunctor a ha B).app (op ⦋0⦌) (nerveEquiv.symm ModuleWord.module, v) = _
      rw [← ModuleWord.letter_univ]
      exact ComposableArrows.ext₀ (ModuleWord.letterTensor_letter Set.univ
        ((JoinFam.mapMonotone (levelPair a ha)).obj (JoinFam.vertexFam (B.app _ v)))
          ⟨fun x => x.1.2, fun _ _ h => h.2⟩ (fun _ _ => rfl) fun h => absurd (Set.mem_univ _) h)

/-- An action on `B` has the values of `B` at the module colour. -/
theorem wordValue_module_of_mem {G : nerve ModuleWord.{u} ⊗ O ⟶ nerve (JoinFam L)}
    (hG : homVertexEquiv _ _ G ∈ (moduleBifunctors o (JoinFam.proj L) B).obj _) (t : O _⦋0⦌) {n : ℕ}
    (x : Fin n) : wordValue G ModuleWord.module t (0 : Fin 1) x =
      JoinFam.memOr (JoinFam.vertexFam (B.app _ t)) ⊥ x := by
  have e : ((finProdFinEquiv ((0 : Fin 1), x) : Fin (1 * n)) : ℕ) = x := by
    simp [finProdFinEquiv]
  refine (congrArg (JoinFam.memOr _ ⊥) e).trans ?_
  exact congrArg (fun φ : O ⟶ nerve (JoinFam L) => JoinFam.memOr
      (JoinFam.vertexFam (φ.app _ t)) ⊥ x)
    ((mem_moduleBifunctors_iff G).1 hG).2.2

/-- The algebra that acts on `B` has at most the values of `B`. -/
theorem wordValue_le_of_mem (ho : InnerFibration o)
    {G : nerve ModuleWord.{u} ⊗ O ⟶ nerve (JoinFam L)}
    (hG : homVertexEquiv _ _ G ∈ (moduleBifunctors o (JoinFam.proj L) B).obj _) (w : ModuleWord.{u})
    (t : O _⦋0⦌) (i : Fin w.obj.card) (x : Fin (nerveEquiv (o.app (op ⦋0⦌) t)).card) :
    wordValue G w t i x ≤ JoinFam.memOr (JoinFam.vertexFam (B.app _ t)) ⊥ x := by
  obtain ⟨hGo, hGi, -⟩ := (mem_moduleBifunctors_iff G).1 hG
  have hl : o.app (op ⦋1⦌) (Edge.id t).edge = ComposableArrows.mk₁ (𝟙 (nerveEquiv (o.app _ t))) :=
    altSliceUnder.app_edge_id _ (nerveEquiv.symm_apply_apply _).symm
  have hσ : IsInertEdgeOver o (Edge.id t).edge :=
    (congrArg (IsInertEdgeOver o) (Edge.id_edge t)).mpr
        (FieldTheoryResults.DefectTriple.isInertEdgeOver_σ ho t)
  obtain ⟨S, f, hS, hf, -⟩ := ModuleWord.exists_keep w i
  refine ((wordValue_edge (ι := ModuleFamily.IsWord.ι) hGo f (Edge.id t) hl).1 i (0 : Fin 1) x x
    ((hf i).2 rfl) rfl).trans ?_
  have hm : wordValue G (ModuleWord.letter Set.univ) t (0 : Fin 1) x =
      JoinFam.memOr (JoinFam.vertexFam (B.app _ t)) ⊥ x := by
    rw [ModuleWord.letter_univ]
    exact wordValue_module_of_mem hG t x
  by_cases h : (0 : Fin 1) ∈ S
  · obtain rfl : S = Set.univ := Set.eq_univ_of_forall fun j => Subsingleton.elim (0 : Fin 1) j ▸ h
    exact hm.le
  · obtain rfl : S = ∅ :=
      Set.eq_empty_of_forall_notMem fun j hj => h (Subsingleton.elim j (0 : Fin 1) ▸ hj)
    refine (wordValue_edge (ι := ModuleFamily.IsWord.ι) hGo ModuleWord.toAlgebra (Edge.id t) hl).2
      (hGi _ _ (ModuleWord.isInertEdgeOver_mk₁ ModuleWord.toAlgebra
          (ModuleWord.isInert_of_forall_iff
        ModuleWord.toAlgebra_eq_some.{u}) (fun _ : Fin 1 => (0 : Fin 2)) fun _ => rfl) hσ).2 _ _ _
          fun k y _ hy => ?_
    obtain rfl : y = x := Option.some.inj hy
    exact ((wordValue_edge (ι := ModuleFamily.IsWord.ι) hGo ModuleWord.act (Edge.id t) hl).1 k
      (0 : Fin 1) y y rfl rfl).trans hm.le

/-- The value of an action at a word and a letter is that at the letter alone. -/
theorem exists_wordValue_letter_eq (ho : InnerFibration o)
    {G : nerve ModuleWord.{u} ⊗ O ⟶ nerve (JoinFam L)}
    (hG : homVertexEquiv _ _ G ∈ (moduleBifunctors o (JoinFam.proj L) B).obj _) (w : ModuleWord.{u})
    (t : O _⦋0⦌) (i : Fin w.obj.card) (x : Fin (nerveEquiv (o.app (op ⦋0⦌) t)).card) :
    ∃ S : Set (Fin 1), ((0 : Fin 1) ∈ S ↔ w.obj.IsModuleAt i) ∧
      wordValue G (ModuleWord.letter S) t (0 : Fin 1) x = wordValue G w t i x := by
  obtain ⟨hGo, hGi, -⟩ := (mem_moduleBifunctors_iff G).1 hG
  have hl : o.app (op ⦋1⦌) (Edge.id t).edge = ComposableArrows.mk₁ (𝟙 (nerveEquiv (o.app _ t))) :=
    altSliceUnder.app_edge_id _ (nerveEquiv.symm_apply_apply _).symm
  have hσ : IsInertEdgeOver o (Edge.id t).edge :=
    (congrArg (IsInertEdgeOver o) (Edge.id_edge t)).mpr
        (FieldTheoryResults.DefectTriple.isInertEdgeOver_σ ho t)
  obtain ⟨S, f, hS, hf, k, hk⟩ := ModuleWord.exists_keep w i
  obtain ⟨h₁, h₂⟩ := wordValue_edge (ι := ModuleFamily.IsWord.ι) hGo f (Edge.id t) hl
  refine ⟨S, hS, le_antisymm (h₂ (hGi _ _ (ModuleWord.isInertEdgeOver_mk₁ f
    (ModuleWord.isInert_of_forall_iff hf) k hk) hσ).2 _ _ _ fun j y hj hy => ?_)
      (h₁ i (0 : Fin 1) x x ((hf i).2 rfl) rfl)⟩
  obtain rfl : j = i := (hf j).1 hj
  obtain rfl : y = x := Option.some.inj hy
  exact le_rfl

/-- The values of actions increase along their maps. -/
theorem wordValue_le_of_edge {y z : (moduleBifunctors o (JoinFam.proj L) B : SSet.{u}) _⦋0⦌}
    (e : Edge y z) (w : ModuleWord.{u}) (t : O _⦋0⦌) (i : Fin w.obj.card)
    (x : Fin (nerveEquiv (o.app (op ⦋0⦌) t)).card) :
    wordValue ((homVertexEquiv _ _).symm y.1) w t i x ≤
      wordValue ((homVertexEquiv _ _).symm z.1) w t i x := by
  have hQ : moduleBifunctors o (JoinFam.proj L) B ≤ fibre ((ihom _).map (JoinFam.proj L))
      (homVertexEquiv _ NFin.{u} (smashProj ModuleWord.proj o)) := inf_le_left.trans inf_le_left
  have h₀ : (yonedaEquiv.symm e.edge).app _ (SSet.InitialVertex.V 0) = y := by
    refine Eq.trans ?_ e.src_eq
    exact congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => (moduleBifunctors o (JoinFam.proj L) B : SSet.{u}).map θ.op
      e.edge) (by ext i; fin_cases i; rfl)
  have h₁ : (yonedaEquiv.symm e.edge).app _ (SSet.InitialVertex.V 1) = z := by
    refine Eq.trans ?_ e.tgt_eq
    exact congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => (moduleBifunctors o (JoinFam.proj L) B : SSet.{u}).map θ.op
      e.edge) (by ext i; fin_cases i; rfl)
  have h := JoinFam.le_of_edge hQ (yonedaEquiv.symm e.edge) (nerveEquiv.symm w, t)
    (finProdFinEquiv (i, x)) ⊥
  rw [h₀, h₁] at h
  exact h (lt_of_lt_of_eq (finProdFinEquiv (i, x)).2
    (congrArg (fun φ : nerve ModuleWord.{u} ⊗ O ⟶ NFin.{u} =>
      (nerveEquiv (φ.app (op ⦋0⦌) (nerveEquiv.symm w, t))).card)
          (JoinFam.symm_comp_proj hQ y)).symm)

end ChainFactorization
