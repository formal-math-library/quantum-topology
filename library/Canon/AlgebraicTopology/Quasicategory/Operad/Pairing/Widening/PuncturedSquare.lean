import Canon.AlgebraicTopology.Quasicategory.Operad.Pairing
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

universe u

namespace SSet.PairingReductionWidening

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite

theorem mem_reductionFactor_nerve_iff {P Q : Type u} [Preorder P] [Preorder Q] {f : P → Q}
    (hf : Monotone f) (a : P) :
    (nerveEquiv.symm a : (nerve P) _⦋0⦌) ∈
        (reductionFactor (nerveMap hf.functor)).obj (op ⦋0⦌) ↔
      ∀ q, f a ≤ q := by
  have hfix : ∀ g : ⦋0⦌ ⟶ ⦋0⦌, (nerve P).map g.op (nerveEquiv.symm a) = nerveEquiv.symm a := by
    intro g
    obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
    exact ComposableArrows.ext₀ rfl
  have hmem : (nerveEquiv.symm a : (nerve P) _⦋0⦌) ∈
      (reductionFactor (nerveMap hf.functor)).obj (op ⦋0⦌) ↔
        IsHomInitial (nerve Q) ((nerveMap hf.functor).app (op ⦋0⦌) (nerveEquiv.symm a)) := by
    constructor
    · intro h
      have h' := h (𝟙 _)
      simp only [hfix] at h'
      exact h'
    · intro h g
      simp only [hfix]
      exact h
  have hv : (nerveMap hf.functor).app (op ⦋0⦌) (nerveEquiv.symm a) = nerveEquiv.symm (f a) :=
    ComposableArrows.ext₀ rfl
  rw [hmem, hv]
  have toUnit_mem : ∀ {Y : SSet.{u}}, IsTerminal Y → trivialFibrations (toUnit Y) := by
    intro Y hY
    have : IsIso (toUnit Y) := ⟨⟨hY.from _, hY.hom_ext _ _, isTerminalTensorUnit.hom_ext _ _⟩⟩
    exact MorphismProperty.rlp_of_isIso _ _
  have const_app_vertex : ∀ {Z Y : SSet.{u}} (y : Y _⦋0⦌) (z : Z _⦋0⦌),
      (const y : Z ⟶ Y).app _ z = y := by
    intro Z Y y z
    change Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y
    rw [show (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 (Opposite.op ⦋0⦌) from
      Quiver.Hom.unop_inj (Subsingleton.elim _ _)]
    simp
  have nerve_hom_ext : ∀ {Z : SSet.{u}} {F G : Z ⟶ nerve Q},
      (∀ z : Z _⦋0⦌, F.app _ z = G.app _ z) → F = G := by
    intro Z F G h
    ext ⟨⟨n⟩⟩ : 3
    funext σ
    refine ComposableArrows.ext (F := F.app _ σ) (G := G.app _ σ) (fun i => ?_)
      (fun _ _ => Subsingleton.elim _ _)
    have e := congrArg (fun τ : ComposableArrows Q 0 => τ.obj 0)
      (h (Z.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op σ))
    simp only [NatTrans.naturality_apply] at e
    exact e
  have edge_app_zero : ∀ {X : SSet.{u}} {x y : X _⦋0⦌} (e : Edge x y),
      (yonedaEquiv.symm e.edge).app _ (stdSimplex.obj₀Equiv.symm 0) = x := by
    intro X x y e
    obtain ⟨g, hg⟩ : ∃ g, e.edge = yonedaEquiv g := ⟨_, (Equiv.apply_symm_apply _ _).symm⟩
    rw [hg, Equiv.symm_apply_apply, ← e.src_eq, hg, ← stdSimplex.yonedaEquiv_δ_comp,
      stdSimplex.δ_one_eq_const]
    rfl
  have edge_app_one : ∀ {X : SSet.{u}} {x y : X _⦋0⦌} (e : Edge x y),
      (yonedaEquiv.symm e.edge).app _ (stdSimplex.obj₀Equiv.symm 1) = y := by
    intro X x y e
    obtain ⟨g, hg⟩ : ∃ g, e.edge = yonedaEquiv g := ⟨_, (Equiv.apply_symm_apply _ _).symm⟩
    rw [hg, Equiv.symm_apply_apply, ← e.tgt_eq, hg, ← stdSimplex.yonedaEquiv_δ_comp,
      stdSimplex.δ_zero_eq_const]
    rfl
  have isTerminal_homSpace : ∀ {x y : (nerve Q) _⦋0⦌} (E : (Δ[1] : SSet.{u}) ⟶ nerve Q),
      E.app _ (stdSimplex.obj₀Equiv.symm 0) = x → E.app _ (stdSimplex.obj₀Equiv.symm 1) = y →
        IsTerminal (homSpace (nerve Q) x y) := by
    intro x y E h0 h1
    unfold homSpace
    let f0 : (ihom Δ[1]).obj (nerve Q) ⟶ nerve Q ⊗ nerve Q :=
      lift (lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (ihom.ev Δ[1]).app (nerve Q))
        (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ (ihom.ev Δ[1]).app (nerve Q))
    let g0 : (Δ[0] : SSet.{u}) ⟶ nerve Q ⊗ nerve Q := lift (const x) (const y)
    have key {Z : SSet.{u}} (k : Z ⟶ pullback f0 g0) (i : Fin 2) (z : Z _⦋0⦌) :
        (uncurry (k ≫ pullback.fst f0 g0)).app _ (stdSimplex.obj₀Equiv.symm i, z) =
          if i = 0 then x else y := by
      have cond := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
        (f := f0) (g := g0)) (Opposite.op ⦋0⦌)) (k.app _ z)
      fin_cases i
      · exact (congrArg Prod.fst cond).trans
          (const_app_vertex (Z := (Δ[0] : SSet.{u})) x ((pullback.snd f0 g0).app _ (k.app _ z)))
      · show _ = y
        exact (congrArg Prod.snd cond).trans
          (const_app_vertex (Z := (Δ[0] : SSet.{u})) y ((pullback.snd f0 g0).app _ (k.app _ z)))
    refine IsTerminal.ofUniqueHom (fun Z ↦ pullback.lift (curry (fst _ _ ≫ E))
      (stdSimplex.isTerminalObj₀.from Z) ?_)
      (fun _ _ ↦ pullback.hom_ext (uncurry_injective (nerve_hom_ext ?_))
        (stdSimplex.isTerminalObj₀.hom_ext _ _))
    · apply CartesianMonoidalCategory.hom_ext <;> apply nerve_hom_ext <;> intro z
      · change E.app _ (stdSimplex.obj₀Equiv.symm 0) = (const x).app _ _
        rw [h0, const_app_vertex]
      · change E.app _ (stdSimplex.obj₀Equiv.symm 1) = (const y).app _ _
        rw [h1, const_app_vertex]
    · rintro ⟨t, z⟩
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
      exact (key _ i z).trans (key _ i z).symm
  have nonempty_of_mem : ∀ {Y : SSet.{u}}, trivialFibrations (toUnit Y) →
      Nonempty ((Δ[0] : SSet.{u}) ⟶ Y) := by
    intro Y h
    have := h (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (MorphismProperty.monomorphisms.infer_property _)
    have sq : CommSq ((Subcomplex.isInitialBot (X := Δ[0])).to Y)
        (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι (toUnit Y) (toUnit _) :=
      ⟨(Subcomplex.isInitialBot (X := Δ[0])).hom_ext _ _⟩
    exact ⟨sq.lift⟩
  have nonempty_edge : ∀ (X : SSet.{u}) (x y : X _⦋0⦌),
      ((Δ[0] : SSet.{u}) ⟶ X.homSpace x y) → Nonempty (Edge x y) := by
    intro X x y v
    unfold homSpace at v
    have hv : v ≫ pullback.snd _ _ = 𝟙 _ := stdSimplex.ext₀
    have h' := v ≫= pullback.condition
    rw [← Category.assoc, ← Category.assoc, hv, Category.id_comp] at h'
    obtain ⟨w, hw_def⟩ : ∃ w, w = v ≫ pullback.fst _ _ := ⟨_, rfl⟩
    rw [← hw_def] at h'
    let g : (Δ[1] : SSet.{u}) ⟶ X :=
      lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _ ≫ w) ≫ (ihom.ev Δ[1]).app X
    have key (i : Fin 2) : (const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ g =
        w ≫ lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫ (ihom.ev Δ[1]).app X := by
      simp only [g, ← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Nat.reduceAdd, stdSimplex.obj₀Equiv_symm_apply, comp_lift, Category.comp_id,
          const_comp, NatTrans.comp_app, comp_apply, lift_fst, comp_const]
      · simp only [Category.assoc, lift_snd, Category.comp_id]
        have hΔ : ∀ k : (Δ[0] : SSet.{u}) ⟶ Δ[0], k = 𝟙 _ := fun _ ↦ stdSimplex.ext₀
        rw [← Category.assoc, hΔ (_ ≫ _), Category.id_comp]
    have h0 : w ≫ lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ (ihom.ev Δ[1]).app X =
        const x := by
      have := congrArg (· ≫ fst X X) h'
      simp only [Category.assoc] at this
      exact this
    have h1 : w ≫ lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ (ihom.ev Δ[1]).app X =
        const y := by
      have := congrArg (· ≫ snd X X) h'
      simp only [Category.assoc] at this
      exact this
    refine ⟨Edge.mk (yonedaEquiv g) ?_ ?_⟩
    · apply yonedaEquiv.symm.injective
      rw [← stdSimplex.δ_comp_yonedaEquiv_symm (n := 0), Equiv.symm_apply_apply,
        stdSimplex.δ_one_eq_const, key, yonedaEquiv_symm_zero]
      exact h0
    · apply yonedaEquiv.symm.injective
      rw [← stdSimplex.δ_comp_yonedaEquiv_symm (n := 0), Equiv.symm_apply_apply,
        stdSimplex.δ_zero_eq_const, key, yonedaEquiv_symm_zero]
      exact h1
  constructor
  · intro h q
    obtain ⟨v⟩ := nonempty_of_mem (h (nerveEquiv.symm q))
    obtain ⟨e⟩ := nonempty_edge _ _ _ v
    exact leOfHom (nerve.homEquiv e)
  · intro h w
    obtain ⟨c, rfl⟩ := nerveEquiv.symm.surjective w
    exact toUnit_mem (isTerminal_homSpace _ (edge_app_zero (nerve.edgeMk (homOfLE (h c))))
      (edge_app_one (nerve.edgeMk (homOfLE (h c)))))

theorem reductionFactor_puncturedSquare :
    (∀ x : {p : Fin 2 × Fin 2 // p ≠ (0, 0)},
      nerveEquiv.symm x ∈ (reductionFactor (nerveMap (monotone_snd.comp
        (Subtype.mono_coe fun p : Fin 2 × Fin 2 => p ≠ (0, 0))).functor)).obj (op ⦋0⦌) ↔
        x.1 = (1, 0)) ∧
    ∀ x : {p : Fin 2 × Fin 2 // p ≠ (0, 0)},
      nerveEquiv.symm x ∈ (reductionFactor (nerveMap (monotone_fst.comp
        (Subtype.mono_coe fun p : Fin 2 × Fin 2 => p ≠ (0, 0))).functor)).obj (op ⦋0⦌) ↔
        x.1 = (0, 1) := by
  refine ⟨fun x => ?_, fun x => ?_⟩ <;> rw [mem_reductionFactor_nerve_iff] <;> revert x <;>
    decide

theorem exists_reductionTotal_nerve {P Q R : Type u} [Preorder P] [Preorder Q] [Preorder R]
    {f : P → Q} {g : P → R} (hf : Monotone f) (hg : Monotone g) {c d t : P} (hct : c ≤ t)
    (hdt : d ≤ t) (hfc : f c = f t) (hgd : g d = g t) (hgc : ∀ r, g c ≤ r)
    (hfd : ∀ q, f d ≤ q) :
    ∃ x : (reductionTotal (nerveMap hf.functor) (nerveMap hg.functor)).toSSet _⦋0⦌,
      (reductionToTotal (nerveMap hf.functor) (nerveMap hg.functor)).app _ x =
          (nerveEquiv.symm t : (nerve P) _⦋0⦌) ∧
        (reductionProj (nerveMap hf.functor) (nerveMap hg.functor) ≫ fst _ _ ≫
          Subcomplex.ι _).app _ x = (nerveEquiv.symm c : (nerve P) _⦋0⦌) ∧
        (reductionProj (nerveMap hf.functor) (nerveMap hg.functor) ≫ snd _ _ ≫
          Subcomplex.ι _).app _ x = (nerveEquiv.symm d : (nerve P) _⦋0⦌) := by
  have h01 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  have memFull : ∀ {X : SSet.{u}} {S : X _⦋0⦌ → Prop} {y : X _⦋0⦌}, S y →
      y ∈ (fullSubcomplex X S).obj (op ⦋0⦌) := by
    intro X S y h k
    obtain rfl : k = 𝟙 _ := Subsingleton.elim _ _
    simpa using h
  have hin : ∀ {X E : SSet.{u}} (p : X ⟶ E) (y : X _⦋0⦌),
      y ∈ (reductionFactor p).obj (op ⦋0⦌) → IsHomInitial E (p.app _ y) := by
    intro X E p y h
    simpa using h (𝟙 _)
  have const_app_vertex : ∀ {Z Y : SSet.{u}} (y : Y _⦋0⦌) (z : Z _⦋0⦌),
      (const y : Z ⟶ Y).app _ z = y := by
    intro Z Y y z
    change Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y
    rw [show (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 (Opposite.op ⦋0⦌) from
      Quiver.Hom.unop_inj (Subsingleton.elim _ _)]
    simp
  have nerve_hom_ext : ∀ {S : Type u} [Preorder S] {Z : SSet.{u}} {F G : Z ⟶ nerve S},
      (∀ z : Z _⦋0⦌, F.app _ z = G.app _ z) → F = G := by
    intro S _ Z F G h
    ext ⟨⟨n⟩⟩ : 3
    funext σ
    refine ComposableArrows.ext (F := F.app _ σ) (G := G.app _ σ) (fun i => ?_)
      (fun _ _ => Subsingleton.elim _ _)
    have e := congrArg (fun τ : ComposableArrows S 0 => τ.obj 0)
      (h (Z.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op σ))
    simp only [NatTrans.naturality_apply] at e
    exact e
  have hv : ∀ {S T : Type u} [Preorder S] [Preorder T] {h : S → T} (hh : Monotone h) (a : S),
      (nerveMap hh.functor).app (op ⦋0⦌) (nerveEquiv.symm a) = nerveEquiv.symm (h a) := by
    intros
    exact ComposableArrows.ext₀ rfl
  have edge_app : ∀ {X : SSet.{u}} {x y : X _⦋0⦌} (e : Edge x y),
      (yonedaEquiv.symm e.edge).app _ (stdSimplex.obj₀Equiv.symm 0) = x ∧
        (yonedaEquiv.symm e.edge).app _ (stdSimplex.obj₀Equiv.symm 1) = y := by
    intro X x y e
    obtain ⟨k, hk⟩ : ∃ k, e.edge = yonedaEquiv k := ⟨_, (Equiv.apply_symm_apply _ _).symm⟩
    constructor
    · rw [hk, Equiv.symm_apply_apply, ← e.src_eq, hk, ← stdSimplex.yonedaEquiv_δ_comp,
        stdSimplex.δ_one_eq_const]
      rfl
    · rw [hk, Equiv.symm_apply_apply, ← e.tgt_eq, hk, ← stdSimplex.yonedaEquiv_δ_comp,
        stdSimplex.δ_zero_eq_const]
      rfl
  have vert : ∀ {X E : SSet.{u}} (p : X ⟶ E) (e : (Δ[1] : SSet.{u}) ⟶ X) (z : E _⦋0⦌),
      e ≫ p = const z → ∃ A : (Δ[0] : SSet.{u}) ⟶ verticalArrows p,
        ∀ i, A ≫ verticalArrows.ev p i = const (e.app _ (stdSimplex.obj₀Equiv.symm i)) := by
    intro X E p e z he
    have hc : curry (fst Δ[1] Δ[0] ≫ e) ≫ (ihom Δ[1]).map p =
        yonedaEquiv.symm z ≫ curry (snd Δ[1] E) := by
      rw [← curry_natural_right, ← curry_natural_left, Category.assoc, he, comp_const,
        whiskerLeft_snd, yonedaEquiv_symm_zero, comp_const]
    refine ⟨pullback.lift _ _ hc, fun i => ?_⟩
    have ce : curry (fst Δ[1] Δ[0] ≫ e) ≫ lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫
        (ihom.ev Δ[1]).app X = lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 Δ[0]) ≫
          uncurry (curry (fst Δ[1] Δ[0] ≫ e)) := by
      rw [uncurry_eq, ← Category.assoc, ← Category.assoc]
      congr 1
    rw [verticalArrows.ev, pullback.lift_fst_assoc, evalAt, ce, uncurry_curry, lift_fst_assoc,
      const_comp]
  have vertical : ∀ {S : Type u} [Preorder S] {h : P → S} (hh : Monotone h)
      (E : (Δ[1] : SSet.{u}) ⟶ nerve P) {a b : P},
      E.app _ (stdSimplex.obj₀Equiv.symm 0) = nerveEquiv.symm a →
        E.app _ (stdSimplex.obj₀Equiv.symm 1) = nerveEquiv.symm b → h a = h b →
          E ≫ nerveMap hh.functor = const (nerveEquiv.symm (h a)) := by
    intro S _ h hh E a b ha hb hab
    apply nerve_hom_ext
    intro z
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective z
    refine Eq.trans ?_ (const_app_vertex _ _).symm
    rcases h01 i with rfl | rfl
    · change (nerveMap hh.functor).app _ (E.app _ (stdSimplex.obj₀Equiv.symm 0)) = _
      rw [ha, hv]
    · change (nerveMap hh.functor).app _ (E.app _ (stdSimplex.obj₀Equiv.symm 1)) = _
      rw [hb, hv, hab]
  obtain ⟨E1, E1c, E1t⟩ : ∃ E1 : (Δ[1] : SSet.{u}) ⟶ nerve P,
      E1.app _ (stdSimplex.obj₀Equiv.symm 0) = nerveEquiv.symm c ∧
        E1.app _ (stdSimplex.obj₀Equiv.symm 1) = nerveEquiv.symm t :=
    ⟨_, edge_app (nerve.edgeMk (homOfLE hct))⟩
  obtain ⟨E2, E2d, E2t⟩ : ∃ E2 : (Δ[1] : SSet.{u}) ⟶ nerve P,
      E2.app _ (stdSimplex.obj₀Equiv.symm 0) = nerveEquiv.symm d ∧
        E2.app _ (stdSimplex.obj₀Equiv.symm 1) = nerveEquiv.symm t :=
    ⟨_, edge_app (nerve.edgeMk (homOfLE hdt))⟩
  obtain ⟨A1, hA1⟩ := vert (nerveMap hf.functor) E1 _ (vertical hf E1 E1c E1t hfc)
  obtain ⟨A2, hA2⟩ := vert (nerveMap hg.functor) E2 _ (vertical hg E2 E2d E2t hgd)
  have hA : A1 ≫ verticalArrows.ev (nerveMap hf.functor) 1 =
      A2 ≫ verticalArrows.ev (nerveMap hg.functor) 1 := by
    rw [hA1, hA2, E1t, E2t]
  obtain ⟨B, hB1, hB2⟩ : ∃ B : (Δ[0] : SSet.{u}) ⟶ pullback
      (verticalArrows.ev (nerveMap hf.functor) 1) (verticalArrows.ev (nerveMap hg.functor) 1),
      B ≫ pullback.fst _ _ = A1 ∧ B ≫ pullback.snd _ _ = A2 :=
    ⟨pullback.lift A1 A2 hA, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  have hx0 : (pullback.fst (verticalArrows.ev (nerveMap hf.functor) 1)
      (verticalArrows.ev (nerveMap hg.functor) 1) ≫ verticalArrows.ev (nerveMap hf.functor) 0).app
        _ (yonedaEquiv B) = nerveEquiv.symm c := by
    rw [← yonedaEquiv_comp, ← Category.assoc, hB1, hA1, yonedaEquiv_const, E1c]
  have hx1 : (pullback.fst (verticalArrows.ev (nerveMap hf.functor) 1)
      (verticalArrows.ev (nerveMap hg.functor) 1) ≫ verticalArrows.ev (nerveMap hf.functor) 1).app
        _ (yonedaEquiv B) = nerveEquiv.symm t := by
    rw [← yonedaEquiv_comp, ← Category.assoc, hB1, hA1, yonedaEquiv_const, E1t]
  have hy0 : (pullback.snd (verticalArrows.ev (nerveMap hf.functor) 1)
      (verticalArrows.ev (nerveMap hg.functor) 1) ≫ verticalArrows.ev (nerveMap hg.functor) 0).app
        _ (yonedaEquiv B) = nerveEquiv.symm d := by
    rw [← yonedaEquiv_comp, ← Category.assoc, hB2, hA2, yonedaEquiv_const, E2d]
  have memx : yonedaEquiv B ∈
      (reductionTotal (nerveMap hf.functor) (nerveMap hg.functor)).obj (op ⦋0⦌) := by
    refine memFull ⟨?_, ?_⟩
    · rw [hx0]
      exact hin _ _ ((mem_reductionFactor_nerve_iff hg c).2 hgc)
    · rw [hy0]
      exact hin _ _ ((mem_reductionFactor_nerve_iff hf d).2 hfd)
  refine ⟨⟨yonedaEquiv B, memx⟩, ?_, ?_, ?_⟩
  · exact hx1
  · have e : reductionProj (nerveMap hf.functor) (nerveMap hg.functor) ≫ fst _ _ ≫
        Subcomplex.ι _ = (reductionTotal (nerveMap hf.functor) (nerveMap hg.functor)).ι ≫
          pullback.fst _ _ ≫ verticalArrows.ev (nerveMap hf.functor) 0 := by
      rw [reductionProj, lift_fst_assoc]
      exact Subcomplex.lift_ι _ _
    rw [e]
    exact hx0
  · have e : reductionProj (nerveMap hf.functor) (nerveMap hg.functor) ≫ snd _ _ ≫
        Subcomplex.ι _ = (reductionTotal (nerveMap hf.functor) (nerveMap hg.functor)).ι ≫
          pullback.snd _ _ ≫ verticalArrows.ev (nerveMap hg.functor) 0 := by
      rw [reductionProj, lift_snd_assoc]
      exact Subcomplex.lift_ι _ _
    rw [e]
    exact hy0

theorem reductionTotal_puncturedSquare :
    ∃ x : (reductionTotal
        (nerveMap (monotone_fst.comp
          (Subtype.mono_coe fun p : Fin 2 × Fin 2 => p ≠ (0, 0))).functor)
        (nerveMap (monotone_snd.comp
          (Subtype.mono_coe fun p : Fin 2 × Fin 2 => p ≠ (0, 0))).functor)).toSSet _⦋0⦌,
      (reductionToTotal
          (nerveMap (monotone_fst.comp
            (Subtype.mono_coe fun p : Fin 2 × Fin 2 => p ≠ (0, 0))).functor)
          (nerveMap (monotone_snd.comp
            (Subtype.mono_coe fun p : Fin 2 × Fin 2 => p ≠ (0, 0))).functor)).app _ x =
          nerveEquiv.symm (⟨(1, 1), of_decide_eq_true rfl⟩ : {p : Fin 2 × Fin 2 // p ≠ (0, 0)}) ∧
        (reductionProj
          (nerveMap (monotone_fst.comp
            (Subtype.mono_coe fun p : Fin 2 × Fin 2 => p ≠ (0, 0))).functor)
          (nerveMap (monotone_snd.comp
            (Subtype.mono_coe fun p : Fin 2 × Fin 2 => p ≠ (0, 0))).functor) ≫
          fst _ _ ≫ Subcomplex.ι _).app _ x =
          nerveEquiv.symm (⟨(1, 0), of_decide_eq_true rfl⟩ : {p : Fin 2 × Fin 2 // p ≠ (0, 0)}) ∧
        (reductionProj
          (nerveMap (monotone_fst.comp
            (Subtype.mono_coe fun p : Fin 2 × Fin 2 => p ≠ (0, 0))).functor)
          (nerveMap (monotone_snd.comp
            (Subtype.mono_coe fun p : Fin 2 × Fin 2 => p ≠ (0, 0))).functor) ≫
          snd _ _ ≫ Subcomplex.ι _).app _ x =
          nerveEquiv.symm (⟨(0, 1), of_decide_eq_true rfl⟩ : {p : Fin 2 × Fin 2 // p ≠ (0, 0)}) :=
  exists_reductionTotal_nerve _ _
    (show ((1, 0) : Fin 2 × Fin 2) ≤ (1, 1) from ⟨le_rfl, Fin.zero_le _⟩)
    (show ((0, 1) : Fin 2 × Fin 2) ≤ (1, 1) from ⟨Fin.zero_le _, le_rfl⟩) rfl rfl
    (fun _ => Fin.zero_le _) (fun _ => Fin.zero_le _)

theorem not_weaklyReduced_puncturedSquare :
    ¬ ∃ m : (nerve {p : Fin 2 × Fin 2 // p ≠ (0, 0)}) _⦋0⦌,
      IsHomInitial (nerve {p : Fin 2 × Fin 2 // p ≠ (0, 0)}) m ∧
      IsHomInitial (nerve (Fin 2)) ((nerveMap (monotone_fst.comp
        (Subtype.mono_coe fun p : Fin 2 × Fin 2 => p ≠ (0, 0))).functor).app _ m) ∧
      IsHomInitial (nerve (Fin 2)) ((nerveMap (monotone_snd.comp
        (Subtype.mono_coe fun p : Fin 2 × Fin 2 => p ≠ (0, 0))).functor).app _ m) := by
  rintro ⟨m, -, hC, hD⟩
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective m
  have hmem : ∀ {X E : SSet.{0}} (p : X ⟶ E) (y : X _⦋0⦌), IsHomInitial E (p.app _ y) →
      y ∈ (reductionFactor p).obj (op ⦋0⦌) := fun p y h g => by
    obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
    simpa using h
  have h1 := (mem_reductionFactor_nerve_iff _ x).1 (hmem _ _ hC) 0
  have h2 := (mem_reductionFactor_nerve_iff _ x).1 (hmem _ _ hD) 0
  exact x.2 (Prod.ext (le_antisymm h1 (Fin.zero_le _)) (le_antisymm h2 (Fin.zero_le _)))

theorem weaklyReduced_square :
    ∃ m, IsHomInitial (@nerve (Fin 2 × Fin 2) (Preorder.smallCategory _)) m ∧
      IsHomInitial (nerve (Fin 2)) ((@nerveMap (Fin 2 × Fin 2) (Fin 2) (Preorder.smallCategory _) _
        monotone_fst.functor).app (op ⦋0⦌) m) ∧
      IsHomInitial (nerve (Fin 2)) ((@nerveMap (Fin 2 × Fin 2) (Fin 2) (Preorder.smallCategory _) _
        monotone_snd.functor).app (op ⦋0⦌) m) := by
  have hin : ∀ {X E : SSet.{0}} (p : X ⟶ E) (y : X _⦋0⦌), y ∈ (reductionFactor p).obj (op ⦋0⦌) →
      IsHomInitial E (p.app _ y) := fun p y h => by simpa using h (𝟙 _)
  have h00 (q : Fin 2 × Fin 2) : ((0, 0) : Fin 2 × Fin 2) ≤ q :=
    ⟨Fin.zero_le _, Fin.zero_le _⟩
  have h0 := hin _ _ ((mem_reductionFactor_nerve_iff (monotone_id (α := Fin 2 × Fin 2))
    (0, 0)).2 h00)
  have h1 := hin _ _ ((mem_reductionFactor_nerve_iff (monotone_fst (α := Fin 2) (β := Fin 2))
    (0, 0)).2 fun _ => Fin.zero_le _)
  have h2 := hin _ _ ((mem_reductionFactor_nerve_iff (monotone_snd (α := Fin 2) (β := Fin 2))
    (0, 0)).2 fun _ => Fin.zero_le _)
  exact ⟨_, h0, h1, h2⟩

end SSet.PairingReductionWidening
