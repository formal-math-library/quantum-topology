import Canon.AlgebraicTopology.Quasicategory.Shape.Singular
import Canon.AlgebraicTopology.Quasicategory.Shape.Singular.Sanity
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet HomotopicalAlgebra
  Simplicial

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.Shape.Singular

/-- The enriched restriction `Map(B, Y) ⟶ Map(A, Y)` along `i : A ⟶ B` is Mathlib's
`MonoidalClosed.pre i` at `Y`. -/
theorem eHomWhiskerRight_eq_pre {A B : SSet.{u}} (i : A ⟶ B) (Y : SSet.{u}) :
    eHomWhiskerRight SSet.{u} i Y = (MonoidalClosed.pre i).app Y := by
  ext n x
  apply Functor.functorHom_ext
  intro m t
  ext a
  change (x.app m t) (i.app m a) = (x.app m (t ≫ 𝟙 m)) (i.app m a)
  rw [Category.comp_id]

/-- If `Y ⟶ *` lifts against all monos, so does restriction `Map(X, Y) ⟶ Map(S, Y)`
along a subcomplex `S ⊆ X` (the pushout-product `S ⊗ Δ[n] ∪ X ⊗ ∂Δ[n] ⊆ X ⊗ Δ[n]` is a mono). -/
theorem rlp_pre_ι {X Y : SSet.{u}} (S : X.Subcomplex)
    (hY : (MorphismProperty.monomorphisms SSet.{u}).rlp (terminal.from Y)) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp ((MonoidalClosed.pre S.ι).app Y) := by
  let sq₁₃ := Functor.PullbackObjObj.ofIsTerminal MonoidalClosed.internalHom S.ι
    (terminal.from Y) terminalIsTerminal
  change (MorphismProperty.monomorphisms SSet.{u}).rlp sq₁₃.π
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  rw [← MonoidalClosed.internalHomAdjunction₂.hasLiftingProperty_iff
    (Subcomplex.unionProd.pushoutObjObj.{u} S ∂Δ[n]) sq₁₃,
    Subcomplex.unionProd.pushoutObjObj_ι]
  exact hY _ (show Mono (Subcomplex.ι (S.unionProd ∂Δ[n])) from inferInstance)

/-- The enriched restriction `Map(X, Y) ⟶ Map(S, Y)` along a subcomplex inclusion lifts
against all monos when `Y ⟶ *` does. -/
theorem rlp_eHomWhiskerRight_ι {X Y : SSet.{u}} (S : X.Subcomplex)
    (hY : (MorphismProperty.monomorphisms SSet.{u}).rlp (terminal.from Y)) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (eHomWhiskerRight SSet.{u} S.ι Y) := by
  rw [eHomWhiskerRight_eq_pre]
  exact rlp_pre_ι S hY

lemma horn_ι_eq_const (ε : Fin 2) :
    Λ[1, ε].ι = SSet.const (stdSimplex.obj₀Equiv.{u}.symm ε) := by
  ext m ⟨t, ht⟩
  induction m using Opposite.rec with | op m =>
  obtain ⟨d⟩ := m
  rw [mem_horn_iff_notMem_range] at ht
  obtain ⟨j, hj, hjr⟩ := ht
  refine SSet.stdSimplex.ext _ _ fun k => ?_
  change t k = _
  have : t k ≠ j := fun h => hjr ⟨k, h⟩
  revert this hj
  generalize t k = a
  change ∀ _, _ → a = ε
  fin_cases ε <;> fin_cases j <;> fin_cases a <;> simp

lemma hep {Z Y B : SSet.{u}} [KanComplex Y] (S : B.Subcomplex) (ε : Fin 2)
    (H : Z ⊗ Δ[1] ⟶ Y) (k : Z ⟶ Y)
    (hk : lift (𝟙 Z) (SSet.const (stdSimplex.obj₀Equiv.{u}.symm ε)) ≫ H = k)
    (a : (S : SSet.{u}) ⟶ Z) (b : B ⟶ Y) (hb : S.ι ≫ b = a ≫ k) :
    ∃ l : B ⊗ Δ[1] ⟶ Y, S.ι ▷ Δ[1] ≫ l = a ▷ Δ[1] ≫ H := by
  let sq := Subcomplex.unionProd.pushoutObjObj S Λ[1, ε]
  have hc : S.ι ▷ _ ≫ (fst _ _ ≫ b) = S.toSSet ◁ Λ[1, ε].ι ≫ (a ▷ Δ[1] ≫ H) := by
    have e : S.toSSet ◁ Λ[1, ε].ι ≫ a ▷ Δ[1] =
        fst _ _ ≫ a ≫ lift (𝟙 Z) (SSet.const (stdSimplex.obj₀Equiv.{u}.symm ε)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp [horn_ι_eq_const]
    rw [reassoc_of% e, hk, whiskerRight_fst_assoc, ← hb]
  have hA : anodyneExtensions sq.ι :=
    anodyneExtensions_pushoutObjObjι sq (anodyneExtensions.horn_ι ε)
  have := hA (terminal.from Y) (by rw [← HomotopicalAlgebra.fibration_iff]; infer_instance)
  have sq' : CommSq (sq.isPushout.desc _ _ hc) sq.ι (terminal.from Y) (terminal.from _) :=
    ⟨by subsingleton⟩
  refine ⟨sq'.lift, ?_⟩
  rw [show S.ι ▷ Δ[1] = sq.inr ≫ sq.ι from sq.inr_ι.symm, Category.assoc,
    sq'.fac_left]
  exact sq.isPushout.inr_desc _ _ hc

/-- A homotopy from a map `Z ⊗ Δ[1] ⟶ Y` and its two ends. -/
noncomputable def homotopyMk {Z Y : SSet.{u}} {f g : Z ⟶ Y} (h : Z ⊗ Δ[1] ⟶ Y)
    (h₀ : ι₀ ≫ h = f) (h₁ : ι₁ ≫ h = g) : SSet.Homotopy f g where
  h := h
  h₀ := h₀
  h₁ := h₁
  rel := by ext m ⟨⟨x, hx⟩, _⟩; exact hx.elim

/-- `f : Z ⟶ Y` carries every map from a subcomplex `S` of `B` to a map extending to
`B`. -/
def Extends {Z Y B : SSet.{u}} (S : B.Subcomplex) (f : Z ⟶ Y) : Prop :=
  ∀ a : (S : SSet.{u}) ⟶ Z, ∃ b : B ⟶ Y, S.ι ≫ b = a ≫ f

theorem extends_iff_of_homotopy {Z Y B : SSet.{u}} [KanComplex Y] (S : B.Subcomplex)
    {f g : Z ⟶ Y} (H : SSet.Homotopy f g) : Extends S f ↔ Extends S g := by
  constructor
  · intro hf a
    obtain ⟨b, hb⟩ := hf a
    obtain ⟨l, hl⟩ := hep S 0 H.h f H.h₀ a b hb
    refine ⟨ι₁ ≫ l, ?_⟩
    rw [← ι₁_comp_assoc, hl, ι₁_comp_assoc, H.h₁]
  · intro hg a
    obtain ⟨b, hb⟩ := hg a
    obtain ⟨l, hl⟩ := hep S 1 H.h g H.h₁ a b hb
    refine ⟨ι₀ ≫ l, ?_⟩
    rw [← ι₀_comp_assoc, hl, ι₀_comp_assoc, H.h₀]

theorem extends_iff_of_eqvGen {Z Y B : SSet.{u}} [KanComplex Y] (S : B.Subcomplex)
    {f g : Z ⟶ Y} (h : Relation.EqvGen (fun a b : Z ⟶ Y ↦ Nonempty (SSet.Homotopy a b)) f g) :
    Extends S f ↔ Extends S g := by
  induction h with
  | rel a b r => exact extends_iff_of_homotopy S r.some
  | refl a => exact Iff.rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- A Kan complex `Y` with `Y ⟶ *` a weak equivalence is trivially fibrant: `Y ⟶ *` lifts
against every monomorphism. -/
theorem rlp_terminal_from {W : SSet.{u}} [KanComplex W]
    (hY : SSet.IsWeakEquivalence (toUnit W)) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (terminal.from W) := by
  obtain ⟨c, hc⟩ := (hY W).1 (𝟙 W)
  rw [rlp_monomorphisms]
  rintro P Q _ ⟨n⟩
  have h₀ : Extends ∂Δ[n] (toUnit W ≫ c) := fun a =>
    ⟨toUnit _ ≫ c, by rw [← Category.assoc, ← Category.assoc]; congr 1⟩
  have h₁ := (extends_iff_of_eqvGen ∂Δ[n] hc).1 h₀
  refine ⟨fun {t _} _ => ?_⟩
  obtain ⟨b, hb⟩ := h₁ t
  exact ⟨⟨CommSq.LiftStruct.mk b (by rw [hb, Category.comp_id]) (by subsingleton)⟩⟩

/-- The value at vertex `0` of a simplex of `Δ[1]`. -/
noncomputable def vert₀ {m : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u}).obj m) : Fin 2 :=
  (stdSimplex.objEquiv t).toOrderHom 0

theorem vert₀_map {m m' : SimplexCategoryᵒᵖ} (θ : m ⟶ m') (t : (∂Δ[1] : SSet.{u}).obj m) :
    vert₀ ((Δ[1] : SSet.{u}).map θ t.1) = vert₀ t.1 := by
  induction m using Opposite.rec with | op m =>
  induction m' using Opposite.rec with | op m' =>
  obtain ⟨d⟩ := m
  obtain ⟨d'⟩ := m'
  obtain ⟨t, ht⟩ := t
  rw [mem_boundary_iff_notMem_range] at ht
  obtain ⟨j, hj⟩ := ht
  change t (θ.unop.toOrderHom 0) = t 0
  have h1 : t (θ.unop.toOrderHom 0) ≠ j := fun h => hj ⟨_, h⟩
  have h2 : t 0 ≠ j := fun h => hj ⟨_, h⟩
  revert h1 h2
  generalize t (θ.unop.toOrderHom 0) = a
  generalize t 0 = b
  fin_cases a <;> fin_cases b <;> fin_cases j <;> simp

/-- The map `A ⊗ ∂Δ[1] ⟶ A` which is `q` at the end `0` and the identity at the end
`1`. -/
noncomputable def mix {A : SSet.{u}} (q : A ⟶ A) : A ⊗ (∂Δ[1] : SSet.{u}) ⟶ A where
  app m := ↾fun x => if vert₀ x.2.1 = 0 then q.app m x.1 else x.1
  naturality m m' θ := by
    ext ⟨x, t⟩
    change (if vert₀ ((Δ[1] : SSet.{u}).map θ t.1) = 0 then _ else _) =
      A.map θ (if _ then _ else _)
    rw [vert₀_map]
    split_ifs
    · exact NatTrans.naturality_apply q θ x
    · rfl

/-- The vertex `ε` of `∂Δ[1]`. -/
noncomputable def bdVert (ε : Fin 2) : (∂Δ[1] : SSet.{u}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm ε, by
    rw [mem_boundary_iff_notMem_range]
    refine ⟨1 - ε, ?_⟩
    rintro ⟨k, hk⟩
    revert hk
    fin_cases ε <;> fin_cases k <;> decide⟩

theorem ι_bdVert (ε : Fin 2) {A : SSet.{u}} :
    lift (𝟙 A) (SSet.const (bdVert ε)) ≫ A ◁ ∂Δ[1].ι =
      lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.{u}.symm ε)) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp; rfl

theorem ι_bdVert_mix (ε : Fin 2) {A : SSet.{u}} (q : A ⟶ A) :
    lift (𝟙 A) (SSet.const (bdVert ε)) ≫ mix q = if ε = 0 then q else 𝟙 A := by
  fin_cases ε <;> ext m x <;> rfl

instance {A : SSet.{u}} : Mono (A ◁ ∂Δ[1].ι) := by
  rw [NatTrans.mono_iff_mono_app]
  intro m
  rw [mono_iff_injective]
  rintro ⟨x, t⟩ ⟨x', t'⟩ h
  change (x, t.1) = (x', t'.1) at h
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  exact Prod.ext h₁ (Subtype.ext h₂)

/-- A map lifting against every monomorphism (a trivial fibration) is a weak equivalence. -/
theorem isWeakEquivalence_of_rlp {A B : SSet.{u}} {p : A ⟶ B}
    (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p) : SSet.IsWeakEquivalence p := by
  have := hp (⊥ : B.Subcomplex).ι (show Mono _ from inferInstance)
  have sq : CommSq (Subcomplex.isInitialBot.to A) (⊥ : B.Subcomplex).ι p (𝟙 B) :=
    ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  have hs : sq.lift ≫ p = 𝟙 B := sq.fac_right
  have := hp (A ◁ ∂Δ[1].ι) (show Mono _ from inferInstance)
  have sq₂ : CommSq (mix (p ≫ sq.lift)) (A ◁ ∂Δ[1].ι) p (fst _ _ ≫ p) := ⟨by
    ext m ⟨x, t⟩
    change p.app m (if _ then _ else _) = p.app m x
    split_ifs
    · exact congrArg (fun f => f.app m (p.app m x)) hs
    · rfl⟩
  have H : SSet.Homotopy (p ≫ sq.lift) (𝟙 A) := homotopyMk sq₂.lift
    (by
      change lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.{u}.symm 0)) ≫ sq₂.lift = _
      rw [← ι_bdVert 0, Category.assoc, sq₂.fac_left, ι_bdVert_mix]; rfl)
    (by
      change lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.{u}.symm 1)) ≫ sq₂.lift = _
      rw [← ι_bdVert 1, Category.assoc, sq₂.fac_left, ι_bdVert_mix]; rfl)
  intro K _
  refine ⟨fun g => ⟨sq.lift ≫ g, ?_⟩, fun h h' hh => ?_⟩
  · refine Relation.EqvGen.rel _ _ ⟨homotopyMk (H.h ≫ g) ?_ ?_⟩
    · rw [← Category.assoc, H.h₀, Category.assoc]
    · rw [← Category.assoc, H.h₁, Category.id_comp]
  · simpa only [← Category.assoc, hs, Category.id_comp] using
      ShapeSingular.Sanity.eqvGen_precomp sq.lift hh

theorem rlp_toUnit_iff {Y : SSet.{u}} :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (toUnit Y) ↔
      (MorphismProperty.monomorphisms SSet.{u}).rlp (terminal.from Y) := by
  constructor
  · intro h _ _ i hi
    have := h i hi
    exact ⟨fun {t _} _ => have sq : CommSq t i (toUnit Y) (toUnit _) := ⟨toUnit_unique _ _⟩
      ⟨⟨{ l := sq.lift, fac_left := sq.fac_left, fac_right := terminal.hom_ext _ _ }⟩⟩⟩
  · intro h _ _ i hi
    have := h i hi
    exact ⟨fun {t _} _ =>
      have sq : CommSq t i (terminal.from Y) (terminal.from _) := ⟨terminal.hom_ext _ _⟩
      ⟨⟨{ l := sq.lift, fac_left := sq.fac_left, fac_right := toUnit_unique _ _ }⟩⟩⟩

/-- The codiscrete simplicial set on `Bool` (the nerve of the codiscrete groupoid on two
objects): an `n`-simplex is any `n + 1`-tuple of vertices. -/
def codiscreteBool : SSet.{0} where
  obj m := Fin (m.unop.len + 1) → Bool
  map θ := ↾fun σ => σ ∘ θ.unop.toOrderHom

/-- The discrete simplicial set on `Bool`, `∂Δ[1]` up to isomorphism: two points. -/
def discreteBool : SSet.{0} := (Functor.const _).obj Bool

theorem rlp_codiscreteBool :
    (MorphismProperty.monomorphisms SSet.{0}).rlp (toUnit codiscreteBool) := by
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {t _} _ => ?_⟩
  let σ : codiscreteBool _⦋n⦌ := fun k => if h : ∃ j, j ≠ k then
    t.app _ ⟨SSet.stdSimplex.const n k (Opposite.op ⦋0⦌), by
      rw [mem_boundary_iff_notMem_range]
      obtain ⟨j, hj⟩ := h
      exact ⟨j, by rintro ⟨i, hi⟩; exact hj hi.symm⟩⟩ 0 else false
  refine ⟨⟨{ l := yonedaEquiv.symm σ, fac_left := ?_, fac_right := toUnit_unique _ _ }⟩⟩
  ext m ⟨x, hx⟩
  induction m using Opposite.rec with | op m =>
  obtain ⟨d⟩ := m
  funext i
  change σ (x i) = _
  have hx' := hx
  rw [mem_boundary_iff_notMem_range] at hx'
  obtain ⟨j, hj⟩ := hx'
  have h : ∃ j, j ≠ x i := ⟨j, fun h => hj ⟨i, h.symm⟩⟩
  simp only [σ, dif_pos h]
  have e := congrArg (fun f => f 0)
    (NatTrans.naturality_apply t (SimplexCategory.const ⦋0⦌ ⦋d⦌ i).op ⟨x, hx⟩)
  refine Eq.trans ?_ e
  congr 2

theorem discreteBool_app {n : SimplexCategory} (g : SSet.stdSimplex.obj n ⟶ discreteBool)
    {m : SimplexCategoryᵒᵖ} (x : (SSet.stdSimplex.obj n).obj m) :
    g.app m x = SSet.yonedaEquiv g := by
  have e : x = (SSet.stdSimplex.obj n).map (SSet.stdSimplex.objEquiv x).op
      (SSet.stdSimplex.objEquiv.symm (𝟙 n)) := by
    rw [SSet.stdSimplex.map_objEquiv_symm]; simp
  rw [e, NatTrans.naturality_apply]
  rfl

theorem discreteBool_val_comp {m n : SimplexCategory}
    (f : SSet.stdSimplex.obj m ⟶ SSet.stdSimplex.obj n)
    (g : SSet.stdSimplex.obj n ⟶ discreteBool) :
    SSet.yonedaEquiv (f ≫ g) = SSet.yonedaEquiv g := by
  rw [SSet.yonedaEquiv_comp, discreteBool_app]

instance kanComplex_discreteBool : KanComplex discreteBool := by
  rw [KanComplex.iff]
  intro n i f hf
  have key : ∀ j k (hj : j ≠ i) (hk : k ≠ i),
      SSet.yonedaEquiv (f j hj) = SSet.yonedaEquiv (f k hk) := by
    intro j k hj hk
    cases n with
    | zero => obtain rfl : j = k := by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
              rfl
    | succ n =>
      rcases lt_trichotomy j k with h | rfl | h
      · have := congrArg SSet.yonedaEquiv (hf j k hj hk h)
        rwa [discreteBool_val_comp, discreteBool_val_comp] at this
      · rfl
      · have := congrArg SSet.yonedaEquiv (hf k j hk hj h)
        rw [discreteBool_val_comp, discreteBool_val_comp] at this; exact this.symm
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, j₀ ≠ i := ⟨i.succAbove 0, Fin.succAbove_ne i 0⟩
  let b : Bool := SSet.yonedaEquiv (f j₀ hj₀)
  refine ⟨(SSet.yonedaEquiv (X := discreteBool) (n := ⦋n + 1⦌)).symm b,
    fun j hj => SSet.yonedaEquiv.injective ?_⟩
  rw [discreteBool_val_comp]
  exact (Equiv.apply_symm_apply _ b).trans (key j₀ j hj₀ hj)

open TopologicalSpace Opposite Enriched.FunctorCategory

/-- The one-point space. -/
abbrev pointSpace : TopCat.{0} := TopCat.of PUnit.{1}

theorem opens_cases (j : (Opens pointSpace)ᵒᵖ) : j = op ⊥ ∨ j = op ⊤ := by
  by_cases h : PUnit.unit ∈ j.unop
  · right; apply unop_injective; ext ⟨⟩; simpa using h
  · left; apply unop_injective; ext ⟨⟩; simpa using h

theorem op_bot_ne_op_top : (op ⊥ : (Opens pointSpace)ᵒᵖ) ≠ op ⊤ := fun h => by
  have : PUnit.unit ∈ ((op ⊤ : (Opens pointSpace)ᵒᵖ).unop : Set pointSpace) := trivial
  rw [← h] at this; exact this

/-- The restriction `op ⊤ ⟶ op ⊥` of opens of the point. -/
abbrev restr : (op ⊤ : (Opens pointSpace)ᵒᵖ) ⟶ op ⊥ := (homOfLE bot_le).op

variable {F G : pointSpace.Presheaf SSet.{0}} {T : SSet.{0}}

open Classical in
/-- A map into `Map(F, G)` over the point from its two components, at `⊤` and `⊥`. -/
noncomputable def endLift
    (p : T ⟶ EnrichedCategory.Hom (V := SSet.{0}) (F.obj (op ⊤)) (G.obj (op ⊤)))
    (q : T ⟶ EnrichedCategory.Hom (V := SSet.{0}) (F.obj (op ⊥)) (G.obj (op ⊥)))
    (h : p ≫ eHomWhiskerLeft SSet.{0} _ (G.map restr) =
      q ≫ eHomWhiskerRight SSet.{0} (F.map restr) _) : T ⟶ enrichedHom SSet.{0} F G :=
  end_.lift (fun j => if hj : j = op ⊤ then p ≫ eqToHom (by rw [hj]; rfl) else
      q ≫ eqToHom (by rw [(opens_cases j).resolve_right hj]; rfl)) fun i j f => by
    change _ ≫ eHomWhiskerLeft SSet.{0} _ (G.map f) = _ ≫ eHomWhiskerRight SSet.{0} (F.map f) _
    rcases opens_cases i with rfl | rfl <;> rcases opens_cases j with rfl | rfl
    · obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
      simp [eHomWhiskerLeft_id, eHomWhiskerRight_id]
    · exact absurd (leOfHom f.unop) (by
        intro hle; exact op_bot_ne_op_top (congrArg op (le_antisymm bot_le hle)))
    · obtain rfl : f = restr := Subsingleton.elim _ _
      rw [dif_pos rfl, dif_neg op_bot_ne_op_top]
      exact h
    · obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
      simp [eHomWhiskerLeft_id, eHomWhiskerRight_id]

theorem endLift_top {p q h} : endLift (F := F) (G := G) (T := T) p q h ≫
    enrichedHomπ SSet.{0} F G (op ⊤) = p := by
  erw [end_.lift_π]; rw [dif_pos rfl]; rfl

theorem endLift_bot {p q h} : endLift (F := F) (G := G) (T := T) p q h ≫
    enrichedHomπ SSet.{0} F G (op ⊥) = q := by
  erw [end_.lift_π]; rw [dif_neg op_bot_ne_op_top]; rfl

theorem endExt {a b : T ⟶ enrichedHom SSet.{0} F G}
    (h₁ : a ≫ enrichedHomπ SSet.{0} F G (op ⊤) = b ≫ enrichedHomπ SSet.{0} F G (op ⊤))
    (h₂ : a ≫ enrichedHomπ SSet.{0} F G (op ⊥) = b ≫ enrichedHomπ SSet.{0} F G (op ⊥)) :
    a = b :=
  end_.hom_ext fun j => by rcases opens_cases j with rfl | rfl; exacts [h₂, h₁]

/-- The subcomplex of `codiscreteBool` of the sections of `π^* K` over `j`: all simplices over
`∅`, the constant ones over the point. -/
def sectionsSub (j : (Opens pointSpace)ᵒᵖ) : codiscreteBool.Subcomplex where
  obj m := {σ | (j.unop : Set pointSpace).Nonempty → ∀ k, σ k = σ 0}
  map _ _ hσ hne _ := (hσ hne _).trans (hσ hne _).symm

theorem sectionsSub_mono {i j : (Opens pointSpace)ᵒᵖ} (f : i ⟶ j) :
    sectionsSub i ≤ sectionsSub j := fun _ _ hσ hne =>
  hσ (hne.mono (leOfHom f.unop))

/-- The constant sheaf `π^* K` on the point at the two-point Kan complex `K`: sections
`K` over the point and the contractible codiscrete simplicial set on `Bool` over `∅`. -/
noncomputable def constSheafPresheaf : pointSpace.Presheaf SSet.{0} where
  obj j := (sectionsSub j : SSet.{0})
  map f := Subcomplex.homOfLE (sectionsSub_mono f)

/-- The unit `K ⟶ Γ(π^* K)`. -/
def unitMap : discreteBool ⟶ constSheafPresheaf.obj (op ⊤) where
  app _ := ↾fun b => ⟨fun _ => b, fun _ _ => rfl⟩

/-- The inverse of the unit. -/
def unitInv : constSheafPresheaf.obj (op ⊤) ⟶ discreteBool where
  app _ := ↾fun σ => σ.1 0
  naturality _ _ θ := by
    ext σ; exact σ.2 ⟨PUnit.unit, trivial⟩ _

theorem unitMap_unitInv : unitMap ≫ unitInv = 𝟙 _ := rfl

theorem unitInv_unitMap : unitInv ≫ unitMap = 𝟙 _ := by
  ext m σ; apply Subtype.ext; funext k; exact (σ.2 ⟨PUnit.unit, trivial⟩ k).symm

open modelCategoryQuillen in
/-- A trivially fibrant simplicial set is a Kan complex. -/
theorem kan_of_rlp {Y : SSet.{u}} (h : (MorphismProperty.monomorphisms SSet.{u}).rlp (toUnit Y)) :
    KanComplex Y := by
  refine (isFibrant_iff _).2 ⟨?_⟩
  rw [fibrations_eq]
  intro _ _ _ hf
  simp only [J, MorphismProperty.iSup_iff] at hf
  obtain ⟨n, ⟨i⟩⟩ := hf
  exact (rlp_toUnit_iff.1 h) _ (show Mono _ from inferInstance)

theorem isIso_eHomWhiskerRight {X X' : SSet.{u}} (e : X ⟶ X') [IsIso e] (Y : SSet.{u}) :
    IsIso (eHomWhiskerRight SSet.{u} e Y) :=
  ⟨⟨eHomWhiskerRight SSet.{u} (inv e) Y, by
    rw [← eHomWhiskerRight_comp, IsIso.inv_hom_id, eHomWhiskerRight_id], by
    rw [← eHomWhiskerRight_comp, IsIso.hom_inv_id, eHomWhiskerRight_id]⟩⟩

instance : IsIso (sectionsSub (op ⊥)).ι :=
  ⟨⟨{ app _ := ↾fun σ => ⟨σ, fun ⟨_, hx⟩ => hx.elim⟩ }, rfl, rfl⟩⟩

theorem rlp_sections_bot :
    (MorphismProperty.monomorphisms SSet.{0}).rlp (toUnit (constSheafPresheaf.obj (op ⊥))) := by
  have e : toUnit (constSheafPresheaf.obj (op ⊥)) =
      (sectionsSub (op ⊥)).ι ≫ toUnit codiscreteBool := toUnit_unique _ _
  rw [e]
  exact MorphismProperty.comp_mem _ _ _ (MorphismProperty.rlp_of_isIso _ _) rlp_codiscreteBool

instance : IsIso unitInv := ⟨unitMap, unitInv_unitMap, unitMap_unitInv⟩

open modelCategoryQuillen in
theorem kan_sections (j : (Opens pointSpace)ᵒᵖ) : KanComplex (constSheafPresheaf.obj j) := by
  rcases opens_cases j with rfl | rfl
  · exact kan_of_rlp rlp_sections_bot
  · exact isFibrant_of_fibration unitInv

/-- `Map(A, Y)` is trivially fibrant if `Y` is. -/
theorem rlp_eHom (A : SSet.{u}) {Y : SSet.{u}}
    (hY : (MorphismProperty.monomorphisms SSet.{u}).rlp (toUnit Y)) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      (toUnit (EnrichedCategory.Hom (V := SSet.{u}) A Y)) := by
  have hb : IsEmpty (((⊥ : A.Subcomplex) : SSet.{u}).obj (op ⦋0⦌)) := ⟨fun x => x.2.elim⟩
  have : IsIso (toUnit
      (EnrichedCategory.Hom (V := SSet.{u}) ((⊥ : A.Subcomplex) : SSet.{u}) Y)) :=
    ⟨⟨ShapeSingular.Sanity.toSubsingleton (ShapeSingular.Sanity.subsingleton_eHom_of_isEmpty hb)
      (fun _ => (unitHomEquiv _) (eHomEquiv SSet.{u} (ShapeSingular.Sanity.fromIsEmpty hb Y))),
      ShapeSingular.Sanity.hom_ext_of_subsingleton
        (ShapeSingular.Sanity.subsingleton_eHom_of_isEmpty hb) _ _, toUnit_unique _ _⟩⟩
  have e : toUnit (EnrichedCategory.Hom (V := SSet.{u}) A Y) =
      eHomWhiskerRight SSet.{u} (⊥ : A.Subcomplex).ι Y ≫ toUnit _ := toUnit_unique _ _
  rw [e]
  exact MorphismProperty.comp_mem _ _ _
    (rlp_eHomWhiskerRight_ι _ (rlp_toUnit_iff.1 hY)) (MorphismProperty.rlp_of_isIso _ _)

open ShapeSingular.Sanity

theorem descentMap_self {X : TopCat.{u}} (F : X.Presheaf SSet.{u}) (R : Set (Opens X))
    (h : R ⊆ R) : TopCat.Presheaf.descentMap F h = 𝟙 _ :=
  enriched_id_comp SSet.{u} _ _

/-- The weight `W_{↓⊥}` on the point. -/
noncomputable abbrev weightBot : pointSpace.Presheaf SSet.{0} :=
  TopCat.Presheaf.sieveWeight pointSpace (Set.Iic ⊥)

theorem isEmpty_weightBot_top : IsEmpty ((weightBot.obj (op ⊤)) _⦋0⦌) :=
  ⟨fun x => op_bot_ne_op_top (congrArg op (le_antisymm bot_le
    (((nerveEquiv x).2.2).trans (Set.mem_Iic.1 (nerveEquiv x).2.1))))⟩

/-- The unique map into `Map(W_{↓⊥}(⊤), Y)`, a point. -/
noncomputable def toWeightTop (T Y : SSet.{0}) :
    T ⟶ EnrichedCategory.Hom (V := SSet.{0}) (weightBot.obj (op ⊤)) Y :=
  toSubsingleton (subsingleton_eHom_of_isEmpty isEmpty_weightBot_top)
    (fun _ => (unitHomEquiv _) (eHomEquiv SSet.{0} (fromIsEmpty isEmpty_weightBot_top Y)))

/-- `Map(W_{↓⊥}(⊥), F(⊥)) ⟶ Map(W_{↓⊥}, F)`. -/
noncomputable def botToWeight (F : pointSpace.Presheaf SSet.{0}) :
    EnrichedCategory.Hom (V := SSet.{0}) (weightBot.obj (op ⊥)) (F.obj (op ⊥)) ⟶
      enrichedHom SSet.{0} weightBot F :=
  endLift (toWeightTop _ _) (𝟙 _)
    (hom_ext_of_subsingleton (subsingleton_eHom_of_isEmpty isEmpty_weightBot_top) _ _)

theorem π_botToWeight (F : pointSpace.Presheaf SSet.{0}) :
    enrichedHomπ SSet.{0} weightBot F (op ⊥) ≫ botToWeight F = 𝟙 _ :=
  endExt (hom_ext_of_subsingleton (subsingleton_eHom_of_isEmpty isEmpty_weightBot_top) _ _)
    (by rw [Category.assoc, botToWeight, endLift_bot, Category.comp_id, Category.id_comp])

/-- The vertex `⊥` of `W_{↓⊥}(⊥)`. -/
noncomputable def ptBot : (weightBot.obj (op ⊥)) _⦋0⦌ :=
  nerveEquiv.symm ⟨⊥, Set.mem_Iic.2 le_rfl, le_rfl⟩

/-- On the point, the sections over `∅` of every sheaf are trivially fibrant. -/
theorem rlp_sheaf_bot (G : pointSpace.Presheaf SSet.{0})
    (hG : TopCat.Presheaf.IsHomotopySheaf G) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp (terminal.from (G.obj (op ⊥))) := by
  have := hG.1 (op ⊥)
  refine rlp_terminal_from ?_
  have hd := hG.2 ⊥ ∅ (Set.empty_subset _) isLowerSet_empty (by simp)
  have hM : SSet.IsWeakEquivalence (toUnit (enrichedHom SSet.{0} weightBot G)) :=
    isWeakEquivalence_of_point hd _ (subsingleton_enrichedHom _ _ fun V =>
      subsingleton_eHom_of_isEmpty (isEmpty_sieveWeight_empty V)) subsingleton_unit
      (vertexOfHom (fromEmptyWeight G)) pt
  refine isWeakEquivalence_toUnit_of_retract (constEHom _ _ ≫ botToWeight G)
    (enrichedHomπ SSet.{0} _ G (op ⊥) ≫ evalEHom (subsingleton_initialSheaf (op ⊥)) ptBot _)
    ?_ hM
  rw [Category.assoc, ← Category.assoc (botToWeight G), botToWeight, endLift_bot,
    Category.id_comp, constEHom_evalEHom]

theorem mem_of_nonempty {U : Opens pointSpace} {R : Set (Opens pointSpace)}
    (hR : R ⊆ Set.Iic U) (hcov : ⋃ V ∈ R, (V : Set pointSpace) = U) (hne : R.Nonempty) :
    U ∈ R := by
  rcases opens_cases (op U) with h | h <;> obtain rfl := op_injective h
  · obtain ⟨V, hV⟩ := hne
    rwa [← le_bot_iff.1 (hR hV)]
  · have : PUnit.unit ∈ ⋃ V ∈ R, (V : Set pointSpace) := by rw [hcov]; trivial
    obtain ⟨V, hV, hx⟩ := Set.mem_iUnion₂.1 this
    rcases opens_cases (op V) with h | h <;> obtain rfl := op_injective h
    · exact hx.elim
    · exact hV

theorem isHomotopySheaf_constSheaf : TopCat.Presheaf.IsHomotopySheaf constSheafPresheaf := by
  refine ⟨kan_sections, fun U R hR hlow hcov => ?_⟩
  by_cases hne : R.Nonempty
  · obtain rfl : R = Set.Iic U := le_antisymm hR fun W hW => hlow hW (mem_of_nonempty hR hcov hne)
    rw [descentMap_self]; exact isWeakEquivalence_of_isIso _
  · obtain rfl := Set.not_nonempty_iff_eq_empty.1 hne
    obtain rfl : U = ⊥ := by
      apply SetLike.coe_injective; rw [← hcov]; simp
    refine isWeakEquivalence_of_toUnit _ ?_ (isWeakEquivalence_of_subsingleton _
      (subsingleton_enrichedHom _ _ fun V => subsingleton_eHom_of_isEmpty
        (isEmpty_sieveWeight_empty V)) subsingleton_unit
      fun _ => ⟨vertexOfHom (fromEmptyWeight constSheafPresheaf)⟩)
    exact isWeakEquivalence_toUnit_of_retract _ _ (π_botToWeight _)
      (isWeakEquivalence_of_rlp (rlp_eHom _ rlp_sections_bot))

theorem rlp_of_fac {X Y : SSet.{u}} {S₁ S₂ : X.Subcomplex} (f : (S₁ : SSet.{u}) ⟶ S₂)
    [IsIso S₂.ι] (hf : f ≫ S₂.ι = S₁.ι)
    (hY : (MorphismProperty.monomorphisms SSet.{u}).rlp (terminal.from Y)) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (eHomWhiskerRight SSet.{u} f Y) := by
  have e : f = S₁.ι ≫ inv S₂.ι := by rw [IsIso.eq_comp_inv, hf]
  have := isIso_eHomWhiskerRight (inv S₂.ι) Y
  rw [e, eHomWhiskerRight_comp]
  exact MorphismProperty.comp_mem _ _ _ (MorphismProperty.rlp_of_isIso _ _)
    (rlp_eHomWhiskerRight_ι _ hY)

theorem rlp_restr {Y : SSet.{0}}
    (hY : (MorphismProperty.monomorphisms SSet.{0}).rlp (terminal.from Y)) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp
      (eHomWhiskerRight SSet.{0} (constSheafPresheaf.map restr) Y) :=
  rlp_of_fac (S₁ := sectionsSub (op ⊤)) (S₂ := sectionsSub (op ⊥)) _ rfl hY

/-- The universal map (the composite of the enriched-hom projection `enrichedHomπ` at `⊤` with
whiskering by `unitMap`) has the right lifting property against all monomorphisms, i.e. is a
trivial fibration, for every homotopy sheaf `G` on the point. -/
theorem rlp_universal (G : pointSpace.Presheaf SSet.{0})
    (hG : TopCat.Presheaf.IsHomotopySheaf G) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp
      (enrichedHomπ SSet.{0} constSheafPresheaf G (op ⊤) ≫
        eHomWhiskerRight SSet.{0} unitMap (G.obj (op ⊤))) := by
  intro A B i hi
  have hq := rlp_restr (rlp_sheaf_bot G hG) i hi
  refine ⟨fun {a b} sq => ?_⟩
  let b' := b ≫ eHomWhiskerRight SSet.{0} unitInv (G.obj (op ⊤))
  have hb' : a ≫ enrichedHomπ SSet.{0} constSheafPresheaf G (op ⊤) = i ≫ b' := by
    have := sq.w
    simp only [b']
    rw [← Category.assoc, ← this, Category.assoc, Category.assoc, ← eHomWhiskerRight_comp,
      unitInv_unitMap, eHomWhiskerRight_id, Category.comp_id]
  have sq₂ : CommSq (a ≫ enrichedHomπ SSet.{0} constSheafPresheaf G (op ⊥)) i
      (eHomWhiskerRight SSet.{0} (constSheafPresheaf.map restr) (G.obj (op ⊥)))
      (b' ≫ eHomWhiskerLeft SSet.{0} _ (G.map restr)) := ⟨by
    rw [Category.assoc, ← enrichedHom_condition, ← Category.assoc, hb', Category.assoc]⟩
  refine ⟨⟨CommSq.LiftStruct.mk (endLift b' sq₂.lift sq₂.fac_right.symm) ?_ ?_⟩⟩
  · exact endExt (by rw [Category.assoc, endLift_top, hb'])
      (by rw [Category.assoc, endLift_bot, sq₂.fac_left])
  · rw [← Category.assoc, endLift_top, Category.assoc, ← eHomWhiskerRight_comp,
      unitMap_unitInv, eHomWhiskerRight_id, Category.comp_id]

/-- The constant sheaf `π^* K` on the one-point space at the discrete two-point Kan complex
`K = {0, 1}` (`∂Δ[1]` up to isomorphism): sections `K` over the point, the contractible
codiscrete simplicial set on `Bool` (containing `K`) over `∅`, unit the identity of `K`; its
universal property holds because `Map(π^* K, G) ⟶ Map(K, Γ G)` is the base change of the trivial
fibration `Map(E, G(∅)) ⟶ Map(K, G(∅))`.
See more: Lurie, Higher Algebra, Definition A.4.4 (the constant sheaf `π^* K`).
Catalogue: ht-def-shape-equivalence-2. -/
noncomputable def twoPointConstantSheaf :
    TopCat.Presheaf.ConstantSheaf pointSpace discreteBool where
  sheaf := constSheafPresheaf
  isHomotopySheaf := isHomotopySheaf_constSheaf
  unit := unitMap
  isUniversal G hG := isWeakEquivalence_of_rlp (rlp_universal G hG)

end HT.Witnesses.AlgebraicTopology.Quasicategory.Shape.Singular
