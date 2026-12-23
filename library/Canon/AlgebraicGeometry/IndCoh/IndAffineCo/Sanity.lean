import Canon.AlgebraicGeometry.IndCoh.IndAffineCo
import Mathlib.CategoryTheory.FintypeCat
import Mathlib.CategoryTheory.Category.GaloisConnection

universe w w' v u v' u' v₁ u₁ v₂ u₂

open CategoryTheory Limits Opposite Simplicial
open scoped CategoryTheory.Bicategory

namespace CategoryTheory.PushforwardSystem.Sanity

/-- The pushforward system with `QCoh(c) = D` for every `c`, identity pushforwards and
identity right adjoints. -/
def constSystem (𝒞 : Type) [Category.{0} 𝒞] (D : Type) [Category.{0} D] :
    PushforwardSystem.{0, 0, 0, 0} 𝒞 where
  sections := ((Functor.const 𝒞ᵒᵖ).obj (Cat.of D)).toPseudofunctor'
  push _ := 𝟭 D
  adj _ := Adjunction.id

/-- Over `Y = colim (0 → 1)` with `QCoh = Fin 2`, the lax section `op i ↦ rev i`, whose
transition `0 ⟶ 1` is not invertible. -/
def revSection : Pseudofunctor.LaxSection
    ((𝟭 (Fin 2)).op.toPseudofunctor.comp (constSystem (Fin 2) (Fin 2)).sections) where
  obj x := Fin.rev x.unop
  map {x y} f :=
    (homOfLE (Fin.rev_le_rev.mpr (leOfHom f.unop)) : Fin.rev x.unop ⟶ Fin.rev y.unop)
  map_id _ := by
    first
    | exact Subsingleton.elim _ _
    | rfl
  map_comp _ _ := by
    first
    | exact Subsingleton.elim _ _
    | rfl

/-- Over `Y = colim_ℕ`, with `QCoh = Fin 2`, the constant object `0` of `QCoh^co(Y)`. -/
def constSection : (constSystem ℕ (Fin 2)).coCategory (𝟭 ℕ) :=
  ⟨{ obj := fun _ => (0 : Fin 2)
     map := fun _ => 𝟙 _
     map_id := fun _ => by
       first
       | exact Subsingleton.elim _ _
       | rfl
     map_comp := fun _ _ => by
       first
       | exact Subsingleton.elim _ _
       | rfl },
    fun _ _ _ => IsIso.id _⟩

variable {𝒞 : Type u} [Category.{v} 𝒞] (P : PushforwardSystem.{v, u, v', u'} 𝒞)
  {I : Type w} [Category.{w'} I]

/-- `ev_i : Tot F → F(i)` is faithful when every `j` receives a map from `i` (the
transition maps of a cartesian section are invertible). -/
lemma tot_eval_faithful {J : Type u₁} [Category.{v₁} J] (F : LocallyDiscrete J ⥤ᵖ Cat.{v', u'})
    (i : J) (h : ∀ j, Nonempty (i ⟶ j)) : (Pseudofunctor.Tot.eval F i).Faithful where
  map_injective {K L} {φ ψ} hφψ := by
    apply ObjectProperty.hom_ext
    apply Pseudofunctor.LaxSection.Hom.ext
    funext j
    obtain ⟨a⟩ := h j
    have : IsIso (K.obj.map a) := K.property a
    have h' : φ.hom.app i = ψ.hom.app i := hφψ
    rw [← cancel_epi (K.obj.map a), φ.hom.naturality, ψ.hom.naturality, h']

/-- A morphism of `QCoh^co(Y)` is determined by its components `i^⋆ f`.
Catalogue: rt-con-co-sheaf-categories-functor-y-qcoh-co-∞-ind-affine-ind-schem. -/
theorem coEval_jointly_faithful (X : I ⥤ 𝒞) {K L : P.coCategory X} (f g : K ⟶ L)
    (h : ∀ i, (P.coEval X i).map f = (P.coEval X i).map g) : f = g :=
  ObjectProperty.hom_ext _ (Pseudofunctor.LaxSection.Hom.ext (funext fun i => h i.unop))

/-- If the presentation has a terminal index `⊤` (`Y = Y_⊤` affine), `⊤^⋆ : QCoh^co(Y) → QCoh(Y_⊤)`
is faithful (it fails for lax, non-cartesian systems).
Catalogue: rt-con-co-sheaf-categories-functor-y-qcoh-co-∞-ind-affine-ind-schem. -/
theorem coEval_faithful_of_isTerminal (X : I ⥤ 𝒞) {t : I} (ht : IsTerminal t) :
    (P.coEval X t).Faithful :=
  tot_eval_faithful _ (op t) fun j => ⟨(ht.from j.unop).op⟩

/-- The object of `QCoh^co(∅)`. -/
def emptyObj [IsEmpty I] (X : I ⥤ 𝒞) : P.coCategory X :=
  ⟨⟨fun i => isEmptyElim i.unop, fun {i} _ => isEmptyElim i.unop, fun i => isEmptyElim i.unop,
    fun {i} _ _ _ => isEmptyElim i.unop⟩, fun i _ _ => isEmptyElim i.unop⟩

/-- Degenerate: over the empty presentation (`Y = ∅`), `QCoh^co(Y)` is the terminal category: it
is inhabited and every hom-set has exactly one element.
Catalogue: rt-con-co-sheaf-categories-functor-y-qcoh-co-∞-ind-affine-ind-schem. -/
theorem coCategory_empty [IsEmpty I] (X : I ⥤ 𝒞) :
    Nonempty (P.coCategory X) ∧ ∀ K L : P.coCategory X, Nonempty (Unique (K ⟶ L)) :=
  ⟨⟨emptyObj P X⟩, fun _ _ => ⟨⟨⟨ObjectProperty.homMk
    ⟨fun i => isEmptyElim i.unop, fun {i} _ => isEmptyElim i.unop⟩⟩,
    fun _ => coEval_jointly_faithful P X _ _ fun i => isEmptyElim i⟩⟩⟩

/-- Over `Y = colim (0 → 1)` with `QCoh = Fin 2`, the lax section with the non-invertible
transition `0 ⟶ 1` underlies no object of `QCoh^co(Y)`.
Catalogue: rt-con-co-sheaf-categories-functor-y-qcoh-co-∞-ind-affine-ind-schem. -/
theorem coCategory_ne_revSection :
    ∀ K : (constSystem (Fin 2) (Fin 2)).coCategory (𝟭 (Fin 2)), K.obj ≠ revSection := by
  rintro ⟨K, hK⟩ rfl
  obtain ⟨g, -, -⟩ := (hK (homOfLE (show (0 : Fin 2) ≤ 1 by decide)).op).out
  exact absurd (g.down.down : Fin.rev (0 : Fin 2) ≤ Fin.rev 1) (by decide)

/-- The structure functor `(f^α)^⋆` of `QCoh(U•/Y)^⋆` along `α : [m] → [n]` is right adjoint to
the pushforward `f^α_*` along `f^α : U^{n+1}/Y → U^{m+1}/Y`.
Catalogue: rt-con-co-simplicial-object-qcoh-equivalence-ech-nerve-totalization. -/
theorem cechStar_map_isRightAdjoint (u : Arrow 𝒞)
    [∀ n : ℕ, HasWidePullback.{0} u.right (fun _ : Fin (n + 1) => u.left) fun _ => u.hom]
    {m n : SimplexCategory} (α : m ⟶ n) :
    Nonempty (P.push (u.cechNerve.map α.op) ⊣ ((P.cechStar u).map α.toLoc).toFunctor) :=
  ⟨P.adj _⟩

/-- An object `K` of `Tot(QCoh(U•/Y)^⋆)` is a descent datum: the two pullbacks `(δ⁰)^⋆ K₀` and
`(δ¹)^⋆ K₀` to `U ×_Y U` are isomorphic.
Catalogue: rt-con-co-simplicial-object-qcoh-equivalence-ech-nerve-totalization. -/
theorem cechTot_coface_iso (u : Arrow 𝒞)
    [∀ n : ℕ, HasWidePullback.{0} u.right (fun _ : Fin (n + 1) => u.left) fun _ => u.hom]
    (K : P.cechTot u) :
    Nonempty (((P.cechStar u).map (SimplexCategory.δ (0 : Fin 2)).toLoc).toFunctor.obj
        (K.obj.obj ⦋0⦌) ≅
      ((P.cechStar u).map (SimplexCategory.δ (1 : Fin 2)).toLoc).toFunctor.obj
        (K.obj.obj ⦋0⦌)) := by
  have := K.property (SimplexCategory.δ (0 : Fin 2))
  have := K.property (SimplexCategory.δ (1 : Fin 2))
  exact ⟨asIso (K.obj.map _) ≪≫ (asIso (K.obj.map (SimplexCategory.δ (1 : Fin 2)))).symm⟩

/-- Degenerate: for the identity cover `u = 𝟙_Y` (`U^{n+1}/Y = Y`), the evaluation
`ev₀ : Tot(QCoh(Y•/Y)^⋆) → QCoh(Y)` in degree `0` is faithful.
Catalogue: rt-con-co-simplicial-object-qcoh-equivalence-ech-nerve-totalization. -/
theorem cechTot_eval_zero_faithful_id (Y : 𝒞)
    [∀ n : ℕ, HasWidePullback.{0} (Arrow.mk (𝟙 Y)).right
      (fun _ : Fin (n + 1) => (Arrow.mk (𝟙 Y)).left) fun _ => (Arrow.mk (𝟙 Y)).hom] :
    (Pseudofunctor.Tot.eval (P.cechStar (Arrow.mk (𝟙 Y))) ⦋0⦌).Faithful :=
  tot_eval_faithful _ _ fun n => ⟨SimplexCategory.const _ n 0⟩

/-- Bounded below is a uniform bound: over `Y = colim_ℕ Y_i` with `QCoh(Y_i)^{≥ n}` everything for
`n ≤ -i` and nothing otherwise, the constant object is not in `QCoh^co(Y)^{>-∞}` although each
piece is.
Catalogue: rt-con-co-sheaf-categories-functor-y-qcoh-co-∞-ind-affine-ind-schem. -/
theorem coBoundedBelow_not_uniform :
    ¬ (constSystem ℕ (Fin 2)).coBoundedBelow (fun c n _ => n ≤ -(c : ℤ)) (𝟭 ℕ) constSection := by
  rintro ⟨n, h⟩
  have h' : n ≤ -((n.natAbs + 1 : ℕ) : ℤ) := h (n.natAbs + 1)
  omega

/-- Degenerate: over the empty presentation (`QCoh^co(∅) = 0`) every object is bounded below.
Catalogue: rt-con-co-sheaf-categories-functor-y-qcoh-co-∞-ind-affine-ind-schem. -/
theorem coBoundedBelow_of_isEmpty (coconn : ∀ c : 𝒞, ℤ → ObjectProperty (P.sections.obj ⟨op c⟩))
    [IsEmpty I] (X : I ⥤ 𝒞) (K : P.coCategory X) : P.coBoundedBelow coconn X K :=
  ⟨0, fun i => isEmptyElim i⟩

/-- By the left unit law of (D.7), `(𝟙 ≫ f)_* ≅ 𝟙_* ≫ f_*` is determined by `(𝟙)_* ≅ 𝟭`:
`pushComp (𝟙 Y) f = f_*(pushId⁻¹)` after `𝟙 ≫ f = f`.
Catalogue: rt-con-co-sheaf-categories-functor-y-qcoh-co-∞-ind-affine-ind-schem. -/
theorem CoFunctor.pushComp_id_left_hom_app
    (coconn : ∀ c : 𝒞, ℤ → ObjectProperty (P.sections.obj ⟨op c⟩)) {𝒴 : Type u₁}
    [Category.{v₁} 𝒴] {ι : 𝒴 → Type w} [∀ Y, Category.{w'} (ι Y)] {X : ∀ Y, ι Y ⥤ 𝒞}
    (F : P.CoFunctor coconn X) {Y Y' : 𝒴} (f : Y ⟶ Y') (K : P.coCategory (X Y)) :
    (F.pushComp (𝟙 Y) f).hom.app K =
      eqToHom (by rw [Category.id_comp]; rfl) ≫ (F.push f).map ((F.pushId Y).inv.app K) := by
  have h := congr_app (F.pushComp_id_left f) K
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app,
    eqToHom_app] at h
  erw [Category.comp_id] at h
  rw [← cancel_mono ((F.push f).map ((F.pushId Y).hom.app K)), h, Category.assoc,
    ← Functor.map_comp, Iso.inv_hom_id_app, Functor.map_id, Category.comp_id]

/-- `f^⋆` identifies the transitions along parallel arrows that `f` identifies: if `g, g' : i ⟶ j`
have the same image in `𝒞` and under the reindexing `φ`, the transitions of `f^⋆ K` along `g` and
`g'` agree. For `Y` presented by the parallel pair `a, b : 0 ⇉ 1` constant at `pt` and
`f : Y → pt`, this forces `f^⋆ V = (V, t = 1)`: the twist `(V, t = λ)`, which `pullEval` alone
admits, is excluded by `pullEval_evalTrans`.
Catalogue: rt-con-co-sheaf-categories-functor-y-qcoh-co-∞-ind-affine-ind-schem. -/
theorem CoFunctor.pull_obj_map_eq_of_parallel
    (coconn : ∀ c : 𝒞, ℤ → ObjectProperty (P.sections.obj ⟨op c⟩)) {𝒴 : Type u₁}
    [Category.{v₁} 𝒴] {ι : 𝒴 → Type w} [∀ Y, Category.{w'} (ι Y)] {X : ∀ Y, ι Y ⥤ 𝒞}
    (F : P.CoFunctor coconn X) {Y Y' : 𝒴} (f : Y ⟶ Y') {i j : ι Y} (g g' : i ⟶ j)
    (hX : (X Y).map g = (X Y).map g') (hφ : (F.reindex f).map g = (F.reindex f).map g')
    (K : P.coCategory (X Y')) :
    ((F.pull f).obj K).obj.map g.op =
      eqToHom (congrArg (fun a => (P.sections.map a.op.toLoc).toFunctor.obj
        (((F.pull f).obj K).obj.obj (op j))) hX) ≫ ((F.pull f).obj K).obj.map g'.op := by
  let E (a : (X Y).obj i ⟶ (X Y).obj j) (b : (F.reindex f).obj i ⟶ (F.reindex f).obj j)
      (hn : a ≫ (F.onPieces f).app j = (F.onPieces f).app i ≫ (X Y').map b) :
      (P.sections.map a.op.toLoc).toFunctor.obj (((F.pull f).obj K).obj.obj (op j)) ⟶
        ((F.pull f).obj K).obj.obj (op i) :=
    (P.sections.map a.op.toLoc).toFunctor.map ((F.pullEval f j).hom.app K) ≫
      (Cat.Hom.toNatIso (P.sections.mapComp ((F.onPieces f).app j).op.toLoc
        a.op.toLoc)).inv.app _ ≫
      eqToHom (by
        rw [← Quiver.Hom.comp_toLoc, ← Quiver.Hom.comp_toLoc, ← op_comp, ← op_comp, hn]
        rfl) ≫
      (Cat.Hom.toNatIso (P.sections.mapComp ((X Y').map b).op.toLoc
        ((F.onPieces f).app i).op.toLoc)).hom.app _ ≫
      (P.sections.map ((F.onPieces f).app i).op.toLoc).toFunctor.map (K.obj.map b.op) ≫
      (F.pullEval f i).inv.app K
  have key (a b hn) (ha : a = (X Y).map g') (hb : b = (F.reindex f).map g') :
      E a b hn = eqToHom (by subst ha; rfl) ≫ E _ _ ((F.onPieces f).naturality g') := by
    subst ha hb
    exact (Category.id_comp _).symm
  have hg : _ = E _ _ ((F.onPieces f).naturality g) := F.pullEval_evalTrans f g K
  have hg' : _ = E _ _ ((F.onPieces f).naturality g') := F.pullEval_evalTrans f g' K
  rw [hg, hg']
  exact key _ _ ((F.onPieces f).naturality g) hX hφ

/-- `(f ≫ g)_* ≅ g_* f_*` is pinned: `pushComp f g` is the only isomorphism
`θ : (f ≫ g)_* ≅ g_* f_*` whose conjugate `(f ≫ g)^⋆ ≅ f^⋆ g^⋆`, read through `pullEval` at every
`i`, is the canonical one (`P.sections.mapComp` and the transitions of `K` along the comparison
cospan `reindexCompLeft`, `reindexCompRight`). On
`𝒴 = B(ℤ/2 × ℤ/2)` with identity realisations, the compositor twisted by the 2-cocycle
`c(x, y) = x₂ y₁` would be a second such `θ`.
Catalogue: rt-con-co-sheaf-categories-functor-y-qcoh-co-∞-ind-affine-ind-schem. -/
theorem CoFunctor.pushComp_eq_of_eval
    (coconn : ∀ c : 𝒞, ℤ → ObjectProperty (P.sections.obj ⟨op c⟩)) {𝒴 : Type u₁}
    [Category.{v₁} 𝒴] {ι : 𝒴 → Type w} [∀ Y, Category.{w'} (ι Y)] {X : ∀ Y, ι Y ⥤ 𝒞}
    (F : P.CoFunctor coconn X) {Y Y' Y'' : 𝒴} (f : Y ⟶ Y') (g : Y' ⟶ Y'')
    (θ : F.push (f ≫ g) ≅ F.push f ⋙ F.push g)
    (hθ : ∀ (i : ι Y) (K : P.coCategory (X Y'')),
      (P.coEval (X Y) i).map ((conjugateIsoEquiv (F.adj (f ≫ g)) ((F.adj f).comp (F.adj g))
          θ.symm).hom.app K) =
        (F.pullEval (f ≫ g) i).hom.app K ≫
          (P.sections.map ((F.onPieces (f ≫ g)).app i).op.toLoc).toFunctor.map
            (@inv _ _ _ _ (K.obj.map (F.reindexCompRight f g i).op)
              (K.property (F.reindexCompRight f g i).op)) ≫
          (Cat.Hom.toNatIso (P.sections.mapComp
            ((X Y'').map (F.reindexCompRight f g i)).op.toLoc
            ((F.onPieces (f ≫ g)).app i).op.toLoc)).inv.app _ ≫
          eqToHom (by
            rw [← Quiver.Hom.comp_toLoc, ← Quiver.Hom.comp_toLoc, ← op_comp, ← op_comp,
              ← F.onPieces_comp f g i]) ≫
          (Cat.Hom.toNatIso (P.sections.mapComp
            ((F.onPieces g).app ((F.reindex f).obj i) ≫
              (X Y'').map (F.reindexCompLeft f g i)).op.toLoc
            ((F.onPieces f).app i).op.toLoc)).hom.app _ ≫
          (P.sections.map ((F.onPieces f).app i).op.toLoc).toFunctor.map
            ((Cat.Hom.toNatIso (P.sections.mapComp
              ((X Y'').map (F.reindexCompLeft f g i)).op.toLoc
              ((F.onPieces g).app ((F.reindex f).obj i)).op.toLoc)).hom.app _ ≫
            (P.sections.map ((F.onPieces g).app ((F.reindex f).obj i)).op.toLoc).toFunctor.map
              (K.obj.map (F.reindexCompLeft f g i).op) ≫
            (F.pullEval g ((F.reindex f).obj i)).inv.app K) ≫
          (F.pullEval f i).inv.app ((F.pull g).obj K)) :
    θ = F.pushComp f g := by
  have h : conjugateIsoEquiv (F.adj (f ≫ g)) ((F.adj f).comp (F.adj g)) θ.symm =
      conjugateIsoEquiv (F.adj (f ≫ g)) ((F.adj f).comp (F.adj g)) (F.pushComp f g).symm :=
    Iso.ext (NatTrans.ext (funext fun K => coEval_jointly_faithful P (X Y) _ _ fun i =>
      (hθ i K).trans (F.pushComp_eval f g i K).symm))
  rw [← Iso.symm_symm_eq θ, (conjugateIsoEquiv _ _).injective h, Iso.symm_symm_eq]

/-- `(𝟙_Y)_* ≅ 𝟭` is pinned: `pushId Y` is the only isomorphism `θ : (𝟙_Y)_* ≅ 𝟭` whose conjugate
`(𝟙_Y)^⋆ ≅ 𝟭`, read through `pullEval` at every `i`, is the transition of `K` along `reindexId`.
Catalogue: rt-con-co-sheaf-categories-functor-y-qcoh-co-∞-ind-affine-ind-schem. -/
theorem CoFunctor.pushId_eq_of_eval
    (coconn : ∀ c : 𝒞, ℤ → ObjectProperty (P.sections.obj ⟨op c⟩)) {𝒴 : Type u₁}
    [Category.{v₁} 𝒴] {ι : 𝒴 → Type w} [∀ Y, Category.{w'} (ι Y)] {X : ∀ Y, ι Y ⥤ 𝒞}
    (F : P.CoFunctor coconn X) (Y : 𝒴) (θ : F.push (𝟙 Y) ≅ 𝟭 _)
    (hθ : ∀ (i : ι Y) (K : P.coCategory (X Y)),
      (P.coEval (X Y) i).map
          ((conjugateIsoEquiv (F.adj (𝟙 Y)) Adjunction.id θ.symm).hom.app K) =
        (F.pullEval (𝟙 Y) i).hom.app K ≫ eqToHom (by rw [F.onPieces_id]; rfl) ≫
          K.obj.map (F.reindexId Y i).op) :
    θ = F.pushId Y := by
  have h : conjugateIsoEquiv (F.adj (𝟙 Y)) Adjunction.id θ.symm =
      conjugateIsoEquiv (F.adj (𝟙 Y)) Adjunction.id (F.pushId Y).symm :=
    Iso.ext (NatTrans.ext (funext fun K => coEval_jointly_faithful P (X Y) _ _ fun i =>
      (hθ i K).trans (F.pushId_eval Y i K).symm))
  rw [← Iso.symm_symm_eq θ, (conjugateIsoEquiv _ _).injective h, Iso.symm_symm_eq]

/-- Degenerate: for the empty presentation (`Y = ∅`, `QCoh^co(Y) = 0`), `f_* K` is initial for every
`f : Y ⟶ Y'`: `f_*` is a left adjoint, so it sends `0` to `0`.
Catalogue: rt-con-co-sheaf-categories-functor-y-qcoh-co-∞-ind-affine-ind-schem. -/
theorem CoFunctor.push_obj_isInitial_of_isEmpty
    (coconn : ∀ c : 𝒞, ℤ → ObjectProperty (P.sections.obj ⟨op c⟩)) {𝒴 : Type u₁}
    [Category.{v₁} 𝒴] {ι : 𝒴 → Type w} [∀ Y, Category.{w'} (ι Y)] {X : ∀ Y, ι Y ⥤ 𝒞}
    (F : P.CoFunctor coconn X) {Y Y' : 𝒴} [IsEmpty (ι Y)] (f : Y ⟶ Y')
    (K : P.coCategory (X Y)) : Nonempty (IsInitial ((F.push f).obj K)) := by
  obtain ⟨-, hU⟩ := coCategory_empty P (X Y)
  have hK : IsInitial K :=
    IsInitial.ofUniqueHom (fun L => (hU K L).some.default) fun L m => (hU K L).some.uniq m
  have := (F.adj f).leftAdjoint_preservesColimits
  exact ⟨hK.isInitialObj (F.push f)⟩

/-- Degenerate: for the empty presentation (`Y = ∅`), the value `QCoh^co(Y)^{>-∞}` of (D.7) is the
terminal category: it is inhabited and every hom-set has exactly one element.
Catalogue: rt-con-co-sheaf-categories-functor-y-qcoh-co-∞-ind-affine-ind-schem. -/
theorem CoFunctor.toPseudofunctor_obj_of_isEmpty
    (coconn : ∀ c : 𝒞, ℤ → ObjectProperty (P.sections.obj ⟨op c⟩)) {𝒴 : Type u₁}
    [Category.{v₁} 𝒴] {ι : 𝒴 → Type w} [∀ Y, Category.{w'} (ι Y)] {X : ∀ Y, ι Y ⥤ 𝒞}
    (F : P.CoFunctor coconn X) (Y : 𝒴) [IsEmpty (ι Y)] :
    Nonempty ((CoFunctor.toPseudofunctor P coconn F).obj ⟨Y⟩) ∧
      ∀ K L : (CoFunctor.toPseudofunctor P coconn F).obj ⟨Y⟩, Nonempty (Unique (K ⟶ L)) := by
  obtain ⟨-, hU⟩ := coCategory_empty P (X Y)
  refine ⟨⟨(⟨emptyObj P (X Y), coBoundedBelow_of_isEmpty P coconn (X Y) _⟩ :
    (P.coBoundedBelow coconn (X Y)).FullSubcategory)⟩, fun K L => ?_⟩
  exact ⟨⟨⟨ObjectProperty.homMk (hU K.obj L.obj).some.default⟩, fun m =>
    ObjectProperty.hom_ext _ ((hU K.obj L.obj).some.uniq m.hom)⟩⟩

/-- Degenerate: for the empty presentation (`Y = ∅`), `M_Y` is zero: `M_Y(V)` is initial.
Catalogue: rt-con-comonad-m-y-associated-global-sections-ind-affine-ind-scheme. -/
theorem GlobalSections.comonad_obj_isInitial_of_isEmpty [IsEmpty I] {X : I ⥤ 𝒞} {pt : 𝒞}
    {hpt : IsTerminal pt} (G : P.GlobalSections X hpt) (V : P.sections.obj ⟨op pt⟩) :
    Nonempty (IsInitial (G.comonad.obj V)) := by
  obtain ⟨-, hU⟩ := coCategory_empty P X
  refine ⟨IsInitial.ofUniqueHom
    (fun W => (G.adj.homEquiv _ _).symm
      (hU (G.gammaRight.obj V) (G.gammaRight.obj W)).some.default)
    fun W m => (G.adj.homEquiv _ _).injective ?_⟩
  have := (hU (G.gammaRight.obj V) (G.gammaRight.obj W)).some
  exact Subsingleton.elim _ _

/-- For the one-piece presentation `Y = pt`, `p^⋆ : Vect → QCoh^co(pt)` is fully faithful
(`i^⋆ p^⋆ ≅ (𝟙_pt)^⋆ ≅ 𝟭`), so the counit `M_Y → 𝟭` is invertible: `M_pt ≅ 𝟭`.
Catalogue: rt-con-comonad-m-y-associated-global-sections-ind-affine-ind-scheme. -/
theorem GlobalSections.isIso_comonad_ε_onePiece {pt : 𝒞} {hpt : IsTerminal pt}
    (G : P.GlobalSections ((Functor.const (Discrete PUnit.{w + 1})).obj pt) hpt) :
    IsIso G.comonad.ε := by
  have e : (P.sections.map (hpt.from pt).op.toLoc).toFunctor ≅ 𝟭 _ := by
    rw [show hpt.from pt = 𝟙 pt from hpt.hom_ext _ _]
    exact Cat.Hom.toNatIso (P.sections.mapId ⟨op pt⟩)
  have : (P.coEval ((Functor.const (Discrete PUnit.{w + 1})).obj pt) ⟨⟨⟩⟩).Faithful :=
    tot_eval_faithful _ _ fun _ => ⟨eqToHom (Subsingleton.elim _ _)⟩
  have hff : (G.gammaRight ⋙ P.coEval _ ⟨⟨⟩⟩).FullyFaithful :=
    (Functor.FullyFaithful.id _).ofIso (G.evalGammaRight _ ≪≫ e).symm
  have := hff.full
  have := hff.faithful
  have : G.gammaRight.Faithful := Functor.Faithful.of_comp _ (P.coEval _ ⟨⟨⟩⟩)
  have : G.gammaRight.Full := Functor.Full.of_comp_faithful _ (P.coEval _ ⟨⟨⟩⟩)
  exact inferInstanceAs (IsIso G.adj.counit)

/-- `p^⋆` identifies the transitions along parallel arrows with the same image: if `g, g' : i ⟶ j`
have `X g = X g'`, the transitions of `p^⋆ V` along `g` and `g'` agree. For `Y` presented by the
parallel pair `a, b : 0 ⇉ 1` constant at `S`, this forces `p^⋆ V = (p_S^⋆ V, t = 1)`: the twist
`t = diag(1, λ)` on `p_S^⋆ (V₁, V₂) = V₁ ⊕ V₂`, which `evalGammaRight` alone admits (and which
changes `M_Y(k, 0)` from `(k, k)` to `(k, 0)`), is excluded by `evalGammaRight_evalTrans`.
Catalogue: rt-con-comonad-m-y-associated-global-sections-ind-affine-ind-scheme. -/
theorem GlobalSections.gammaRight_obj_map_eq_of_parallel (X : I ⥤ 𝒞) {pt : 𝒞}
    {hpt : IsTerminal pt} (G : P.GlobalSections X hpt) {i j : I} (g g' : i ⟶ j)
    (h : X.map g = X.map g') (V : P.sections.obj ⟨op pt⟩) :
    (G.gammaRight.obj V).obj.map g.op =
      eqToHom (congrArg (fun a => (P.sections.map a.op.toLoc).toFunctor.obj
        ((G.gammaRight.obj V).obj.obj (op j))) h) ≫ (G.gammaRight.obj V).obj.map g'.op := by
  let E (a : X.obj i ⟶ X.obj j) :
      (P.sections.map a.op.toLoc).toFunctor.obj ((G.gammaRight.obj V).obj.obj (op j)) ⟶
        (G.gammaRight.obj V).obj.obj (op i) :=
    (P.sections.map a.op.toLoc).toFunctor.map ((G.evalGammaRight j).hom.app V) ≫
      (Cat.Hom.toNatIso (P.sections.mapComp (hpt.from (X.obj j)).op.toLoc
        a.op.toLoc)).inv.app V ≫
      eqToHom (by
        rw [← Quiver.Hom.comp_toLoc, ← op_comp,
          hpt.hom_ext (a ≫ hpt.from (X.obj j)) (hpt.from (X.obj i))]) ≫
      (G.evalGammaRight i).inv.app V
  have key (a) (ha : a = X.map g') : E a = eqToHom (by subst ha; rfl) ≫ E (X.map g') := by
    subst ha
    exact (Category.id_comp _).symm
  have hg : _ = E (X.map g) := G.evalGammaRight_evalTrans g V
  have hg' : _ = E (X.map g') := G.evalGammaRight_evalTrans g' V
  rw [hg, hg']
  exact key _ h

noncomputable section

/-- The lowest non-vanishing cohomological degree of a graded vector space, `⊤` for `0`
and `⊥` for an object unbounded below. -/
abbrev Deg : Type := WithBot (WithTop ℤ)

/-- The thin model of `QCoh(S)` for a finite discrete scheme `S`: the lowest degree at
each point, ordered so that `f_*` (the direct sum over the fibres) is left adjoint to `f^⋆`. -/
def DegSheaf (S : Type) : Type := S → Degᵒᵈ

/-- The pointwise order on `QCoh(S)`. -/
instance (S : Type) : PartialOrder (DegSheaf S) := inferInstanceAs (PartialOrder (S → Degᵒᵈ))

/-- The order on `QCoh(S)` is pointwise. -/
lemma DegSheaf.le_iff {S : Type} {M N : DegSheaf S} : M ≤ N ↔ ∀ s, M s ≤ N s := Iff.rfl

/-- `f^⋆ N = N ∘ f`. -/
def degPull {S T : Type} (f : S → T) : DegSheaf T → DegSheaf S := fun N s => N (f s)

open scoped Classical in
/-- `f_* M = (min_{f s = t} M_s)_t`, the lowest degree of `⊕_{f s = t} M_s`. -/
noncomputable def degPush {S T : Type} [Finite S] (f : S → T) : DegSheaf S → DegSheaf T :=
  letI := Fintype.ofFinite S
  fun M t => (Finset.univ.filter fun s => f s = t).sup M

/-- `f_* ⊣ f^⋆` as a Galois connection. -/
lemma degPush_gc {S T : Type} [Finite S] (f : S → T) : GaloisConnection (degPush f) (degPull f) :=
  fun M N => by
    classical
    let _ := Fintype.ofFinite S
    simp only [DegSheaf.le_iff, degPush, degPull]
    refine ⟨fun h s => le_trans ?_ (h (f s)), fun h t => Finset.sup_le fun s hs => ?_⟩
    · exact Finset.le_sup (f := M) (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
    · obtain rfl := (Finset.mem_filter.1 hs).2
      exact h s

/-- `S ↦ QCoh(S)`, `f ↦ f^⋆`, on finite discrete schemes. -/
def degFunctor : FintypeCat.{0}ᵒᵖ ⥤ Cat.{0, 0} where
  obj S := Cat.of (DegSheaf S.unop)
  map f := (Monotone.functor (f := degPull fun s => f.unop s) fun _ _ h =>
    DegSheaf.le_iff.2 fun _ => DegSheaf.le_iff.1 h _).toCatHom

/-- The thin model of `QCoh` with pushforwards on finite discrete schemes. -/
noncomputable def degSystem : PushforwardSystem.{0, 1, 0, 0} FintypeCat.{0} where
  sections := degFunctor.toPseudofunctor'
  push f := (degPush_gc fun s => f s).monotone_l.functor
  adj f := (degPush_gc fun s => f s).adjunction

/-- `QCoh(S)^{≥ n}`: vanishing below degree `n` at every point. -/
def degCoconn (S : FintypeCat.{0}) (n : ℤ) : ObjectProperty (degSystem.sections.obj ⟨op S⟩) :=
  fun M => ∀ s, (((n : WithTop ℤ)) : Deg) ≤ OrderDual.ofDual ((M : DegSheaf S) s)

/-- The presentation `Y_0 = B ↪ Y_1 = B ⊔ pt` (as the subsets `{o | i = 0 → o ≠ none}` of
`Option B`) of the ind-affine scheme `B ⊔ pt`. -/
def pres (B : FintypeCat.{0}) : Fin 2 ⥤ FintypeCat.{0} where
  obj i := FintypeCat.of {o : Option B // i = 0 → o.isSome = true}
  map {i j} h := FintypeCat.homMk fun o => ⟨o.1, fun hj => o.2 (by
    have := leOfHom h
    subst hj
    exact Fin.le_zero_iff.1 this)⟩

/-- The map `i ⟶ 1` to the terminal index. -/
def toOne (i : Fin 2) : i ⟶ 1 := homOfLE (Fin.le_last i)

/-- `(i → 1) ∘ g = (j → 1)` on the pieces. -/
lemma toOne_eq {i j : Fin 2} (X : Fin 2 ⥤ FintypeCat.{0}) (g : j ⟶ i) (s : X.obj j) :
    X.map (toOne i) (X.map g s) = X.map (toOne j) s := by
  rw [← FintypeCat.comp_apply, ← X.map_comp]
  rfl

/-- `1 → 1` is the identity on the piece `Y_1`. -/
lemma toOne_one (X : Fin 2 ⥤ FintypeCat.{0}) (s : X.obj 1) : X.map (toOne 1) s = s := by
  rw [show toOne 1 = 𝟙 _ from Subsingleton.elim _ _, X.map_id]
  rfl

/-- A morphism of `QCoh(S)` from the order. -/
def degHom {S : FintypeCat.{0}} {a b : degSystem.sections.obj ⟨op S⟩}
    (h : @LE.le (DegSheaf S) _ a b) : a ⟶ b :=
  @homOfLE (DegSheaf S) _ a b h

/-- `QCoh(S)` is thin. -/
lemma degHom_eq {S : FintypeCat.{0}} {a b : degSystem.sections.obj ⟨op S⟩} (f g : a ⟶ b) :
    f = g :=
  by rcases f with ⟨⟨_⟩⟩; rcases g with ⟨⟨_⟩⟩; rfl

/-- A morphism between equal objects of `QCoh(S)` is invertible. -/
lemma degIsIso {S : FintypeCat.{0}} {a b : degSystem.sections.obj ⟨op S⟩}
    (h : @Eq (DegSheaf S) a b) (f : a ⟶ b) : IsIso f :=
  ⟨degHom (@le_of_eq (DegSheaf S) _ _ _ h.symm), degHom_eq _ _, degHom_eq _ _⟩

section Tot

variable (X : Fin 2 ⥤ FintypeCat.{0})

/-- The value `K_i ∈ QCoh(Y_i)` of `K ∈ QCoh^co(Y)`. -/
def val (K : degSystem.coCategory X) (i : Fin 2) : DegSheaf (X.obj i) := K.obj.obj (op i)

/-- `QCoh^co(Y)` is thin. -/
lemma coCategory_hom_eq {K L : degSystem.coCategory X} (a b : K ⟶ L) : a = b :=
  ObjectProperty.hom_ext _ (Pseudofunctor.LaxSection.Hom.ext (funext fun _ => degHom_eq _ _))

/-- A morphism of `QCoh^co(Y)` from the pointwise order. -/
def homOfVal {K L : degSystem.coCategory X} (h : ∀ i, val X K i ≤ val X L i) : K ⟶ L :=
  ObjectProperty.homMk ⟨fun i => degHom (h i.unop), fun _ => degHom_eq _ _⟩

/-- An isomorphism of `QCoh^co(Y)` from pointwise equality. -/
def isoOfVal {K L : degSystem.coCategory X} (h : ∀ i, val X K i = val X L i) : K ≅ L :=
  ⟨homOfVal X fun i => le_of_eq (h i), homOfVal X fun i => le_of_eq (h i).symm,
    coCategory_hom_eq X _ _, coCategory_hom_eq X _ _⟩

/-- `K_i = K_1|_{Y_i}` for `K ∈ QCoh^co(Y)` (the transition is invertible). -/
lemma val_eq (K : degSystem.coCategory X) (i : Fin 2) :
    val X K i = degPull (fun s => X.map (toOne i) s) (val X K 1) := by
  have hK := K.property (toOne i).op
  exact (@le_antisymm (DegSheaf (X.obj i)) _ _ _
    (@leOfHom (DegSheaf (X.obj i)) _ _ _ (K.obj.map (toOne i).op))
    (@leOfHom (DegSheaf (X.obj i)) _ _ _ (@inv _ _ _ _ (K.obj.map (toOne i).op) hK))).symm

/-- Restriction along `Y_j → Y_i → Y_1` is restriction along `Y_j → Y_1`. -/
lemma secObj_map_eq (M : DegSheaf (X.obj 1)) {i j : Fin 2} (f : j ⟶ i) :
    degPull (fun s => X.map f s) (degPull (fun s => X.map (toOne i) s) M) =
      degPull (fun s => X.map (toOne j) s) M :=
  funext fun s => congrArg M (toOne_eq X f s)

/-- `QCoh(Y_1) → QCoh^co(Y)`, `M ↦ (M|_{Y_i})_i`. -/
def secObj (M : DegSheaf (X.obj 1)) : degSystem.coCategory X :=
  ⟨{ obj i := (degPull (fun s => X.map (toOne i.unop) s) M : DegSheaf (X.obj i.unop))
     map {_ j} f := degHom (S := X.obj j.unop) (le_of_eq (secObj_map_eq X M f.unop))
     map_id _ := degHom_eq _ _
     map_comp _ _ := degHom_eq _ _ },
    fun _ j f => degIsIso (S := X.obj j.unop) (secObj_map_eq X M f.unop) _⟩

/-- `QCoh(Y_1) → QCoh^co(Y)` as a functor. -/
def sec : DegSheaf (X.obj 1) ⥤ degSystem.coCategory X where
  obj := secObj X
  map h := homOfVal X fun i => DegSheaf.le_iff.2 fun s =>
    DegSheaf.le_iff.1 (leOfHom h) (X.map (toOne i) s)

/-- `QCoh^co(Y) ≃ QCoh(Y_1)` for a presentation with terminal index `1`. -/
def secEquiv : degSystem.coCategory X ≌ DegSheaf (X.obj 1) :=
  Equivalence.mk (degSystem.coEval X 1) (sec X)
    (NatIso.ofComponents (fun K => isoOfVal X fun i => val_eq X K i)
      fun _ => coCategory_hom_eq X _ _)
    (NatIso.ofComponents
      (fun M => eqToIso (funext fun s => congrArg M (toOne_one X s)))
      fun _ => Subsingleton.elim _ _)

end Tot
/-- `f_*` preserves `QCoh^{≥ n}` (the minimum of values `≥ n` is `≥ n`). -/
lemma degPush_coconn {S T : Type} [Finite S] (f : S → T) (M : DegSheaf S) (n : Deg)
    (h : ∀ s, n ≤ OrderDual.ofDual (M s)) (t : T) : n ≤ OrderDual.ofDual (degPush f M t) := by
  let _ := Fintype.ofFinite S
  exact OrderDual.le_toDual.1 (Finset.sup_le fun s _ => OrderDual.le_toDual.2 (h s))

/-- `f` on pieces, `Y_i → Y'_1`, for the reindexing `φ = const 1`. -/
def onP {B B' : FintypeCat.{0}} (f : B ⟶ B') (i : Fin 2) : (pres B).obj i ⟶ (pres B').obj 1 :=
  FintypeCat.homMk fun o => ⟨o.1.map f, fun h => absurd h (by decide)⟩

/-- `f_i : Y_i → Y'_{φ(i)}` as a natural transformation. -/
def onPieces {B B' : FintypeCat.{0}} (f : B ⟶ B') :
    pres B ⟶ (Functor.const (Fin 2)).obj (1 : Fin 2) ⋙ pres B' where
  app := onP f
  naturality _ _ _ := FintypeCat.hom_ext _ _ fun _ => Subtype.ext rfl

/-- `f_*` on `QCoh^co`. -/
def modelPush {B B' : FintypeCat.{0}} (f : B ⟶ B') :
    degSystem.coCategory (pres B) ⥤ degSystem.coCategory (pres B') :=
  (secEquiv (pres B)).functor ⋙ degSystem.push (onP f 1) ⋙ (secEquiv (pres B')).inverse

/-- `f^⋆` on `QCoh^co`. -/
def modelPull {B B' : FintypeCat.{0}} (f : B ⟶ B') :
    degSystem.coCategory (pres B') ⥤ degSystem.coCategory (pres B) :=
  (secEquiv (pres B')).functor ⋙ (degSystem.sections.map (onP f 1).op.toLoc).toFunctor ⋙
    (secEquiv (pres B)).inverse

/-- `f_* ⊣ f^⋆` on `QCoh^co`. -/
def modelAdj {B B' : FintypeCat.{0}} (f : B ⟶ B') : modelPush f ⊣ modelPull f :=
  (secEquiv (pres B)).toAdjunction.comp
    ((degSystem.adj (onP f 1)).comp (secEquiv (pres B')).symm.toAdjunction)

/-- `𝟙` on the piece `Y_1`. -/
lemma onP_id (B : FintypeCat.{0}) (x : (pres B).obj 1) : onP (𝟙 B) 1 x = x := by
  rcases x with ⟨_ | _, _⟩ <;> rfl

/-- `(f ≫ g)` on the piece `Y_1`. -/
lemma onP_comp {B B' B'' : FintypeCat.{0}} (f : B ⟶ B') (g : B' ⟶ B'') (x : (pres B).obj 1) :
    onP g 1 ((pres B').map (toOne 1) (onP f 1 x)) = onP (f ≫ g) 1 x := by
  rcases x with ⟨_ | _, _⟩ <;> rfl

/-- `(𝟙)^⋆ ≅ 𝟭`. -/
def modelPullId (B : FintypeCat.{0}) : 𝟭 _ ≅ modelPull (𝟙 B) :=
  NatIso.ofComponents (fun K => isoOfVal _ fun i => (val_eq _ K i).trans
      (funext fun _ => congrArg (val _ K 1) (onP_id B _).symm))
    fun _ => coCategory_hom_eq _ _ _

/-- `g^⋆ f^⋆ ≅ (f ≫ g)^⋆`. -/
def modelPullComp {B B' B'' : FintypeCat.{0}} (f : B ⟶ B') (g : B' ⟶ B'') :
    modelPull g ⋙ modelPull f ≅ modelPull (f ≫ g) :=
  NatIso.ofComponents (fun K => isoOfVal _ fun _ =>
      funext fun _ => congrArg (val _ K 1) (onP_comp f g _))
    fun _ => coCategory_hom_eq _ _ _

/-- The functor (D.7) on the thin model: finite sets `B` as the ind-affine schemes `B ⊔ pt`
presented by `B ↪ B ⊔ pt` (`ι B = Fin 2`, an injective, non-surjective transition), reindexing
`φ = const 1` and `f_i : Y_i → Y'_1`; `QCoh(S)` is the lowest degree at each point
(`⊥` = unbounded below), `f_*` the fibrewise minimum, and `QCoh(S)^{≥ n}` vanishing below `n`. -/
def modelCoFunctor :
    degSystem.CoFunctor degCoconn (𝒴 := FintypeCat.{0}) (ι := fun _ => Fin 2) pres where
  push := modelPush
  pull := modelPull
  adj := modelAdj
  reindex _ := (Functor.const (Fin 2)).obj 1
  onPieces := onPieces
  pullEval _ _ := NatIso.ofComponents
    (fun K => eqToIso (funext fun _ => congrArg (val _ K 1) (Subtype.ext rfl)))
    fun _ => degHom_eq _ _
  pullEval_evalTrans _ _ _ _ _ := degHom_eq _ _
  pushId B := (modelAdj (𝟙 B)).leftAdjointUniq (Adjunction.id.ofNatIsoRight (modelPullId B))
  pushComp f g := (modelAdj (f ≫ g)).leftAdjointUniq
    (((modelAdj f).comp (modelAdj g)).ofNatIsoRight (modelPullComp f g))
  pushComp_assoc _ _ _ := NatTrans.ext (funext fun _ => coCategory_hom_eq _ _ _)
  pushComp_id_left _ := NatTrans.ext (funext fun _ => coCategory_hom_eq _ _ _)
  pushComp_id_right _ := NatTrans.ext (funext fun _ => coCategory_hom_eq _ _ _)
  reindexId _ i := toOne i
  onPieces_id _ _ :=
    FintypeCat.hom_ext _ _ fun o => Subtype.ext (by rcases o with ⟨_ | _, _⟩ <;> rfl)
  reindexCompIndex _ _ _ := 1
  reindexCompLeft _ _ _ := 𝟙 (1 : Fin 2)
  reindexCompRight _ _ _ := 𝟙 (1 : Fin 2)
  onPieces_comp _ _ _ :=
    FintypeCat.hom_ext _ _ fun o => Subtype.ext (by rcases o with ⟨_ | _, _⟩ <;> rfl)
  pushId_eval _ _ _ := degHom_eq _ _
  pushComp_eval _ _ _ _ := degHom_eq _ _
  push_boundedBelow _ _ := fun ⟨n, h⟩ => ⟨n, fun _ _ => degPush_coconn _ _ _ (h 1) _⟩

/-- The bound is not vacuous: the object `⊥` (unbounded below at every point) of
`QCoh^co(B ⊔ pt)` is not in `QCoh^co(B ⊔ pt)^{>-∞}`. -/
lemma model_not_coBoundedBelow (B : FintypeCat.{0}) :
    ¬ degSystem.coBoundedBelow degCoconn (pres B)
      ((sec (pres B)).obj fun _ => OrderDual.toDual ⊥) := by
  rintro ⟨n, h⟩
  exact WithBot.coe_ne_bot (le_bot_iff.1 (h 1 ⟨none, fun h => absurd h (by decide)⟩))

/-- Non-instance: on the thin model, the value `QCoh^co(B ⊔ pt)^{>-∞}` of (D.7) excludes the object
`⊥` (unbounded below at every point) of `QCoh^co(B ⊔ pt)`: no object of it lies over `⊥`.
Catalogue: rt-con-co-sheaf-categories-functor-y-qcoh-co-∞-ind-affine-ind-schem. -/
theorem modelCoFunctor_toPseudofunctor_obj_ne_bot (B : FintypeCat.{0}) :
    ∀ K : (CoFunctor.toPseudofunctor degSystem degCoconn modelCoFunctor).obj ⟨B⟩,
      (K : (degSystem.coBoundedBelow degCoconn (pres B)).FullSubcategory).obj ≠
        (sec (pres B)).obj fun _ => OrderDual.toDual ⊥ := by
  rintro ⟨K, hK⟩ rfl
  exact model_not_coBoundedBelow B hK

/-- Agreement with Mathlib's `LocallyDiscrete.mkPseudofunctor`: on the thin model, (D.7) is the
pseudofunctor built from `B ↦ QCoh^co(B ⊔ pt)^{>-∞}`, `f ↦ f_*`, `pushBoundedBelowId`,
`pushBoundedBelowComp` (the coherences hold by thinness).
Catalogue: rt-con-co-sheaf-categories-functor-y-qcoh-co-∞-ind-affine-ind-schem. -/
theorem modelCoFunctor_toPseudofunctor_eq_mkPseudofunctor :
    CoFunctor.toPseudofunctor degSystem degCoconn modelCoFunctor =
      LocallyDiscrete.mkPseudofunctor
        (fun B => Cat.of (degSystem.coBoundedBelow degCoconn (pres B)).FullSubcategory)
        (fun f => (CoFunctor.pushBoundedBelow degSystem degCoconn modelCoFunctor f).toCatHom)
        (fun B =>
          Cat.Hom.isoMk (CoFunctor.pushBoundedBelowId degSystem degCoconn modelCoFunctor B))
        (fun f g =>
          Cat.Hom.isoMk (CoFunctor.pushBoundedBelowComp degSystem degCoconn modelCoFunctor f g))
        (fun _ _ _ => by
          ext
          exact ObjectProperty.hom_ext _ (coCategory_hom_eq _ _ _))
        (fun _ => by
          ext
          exact ObjectProperty.hom_ext _ (coCategory_hom_eq _ _ _))
        (fun _ => by
          ext
          exact ObjectProperty.hom_ext _ (coCategory_hom_eq _ _ _)) :=
  rfl

/-- The point `pt = Spec k` of the thin model. -/
def degPt : FintypeCat.{0} := FintypeCat.of PUnit.{1}

/-- `pt` is terminal. -/
def degPt_isTerminal : IsTerminal degPt :=
  IsTerminal.ofUniqueHom (fun _ => FintypeCat.homMk fun _ => PUnit.unit)
    (fun _ _ => FintypeCat.hom_ext _ _ fun _ => rfl)

/-- `Γ(Y, -) ⊣ p^⋆` on the thin model, for the ind-affine scheme `Y = B ⊔ pt` presented by
`Y_0 = B ↪ Y_1 = B ⊔ pt` (two pieces, an injective, non-surjective transition): `Γ(Y, -)` is the
pushforward along `p_1 : Y_1 → pt` (the minimum over the points), `p^⋆ V = (p_i^⋆ V)_i` the
restriction along the cone `(p_i)`, whose transition `Y_0 → Y_1` is the one of the field. -/
def modelGlobalSections (B : FintypeCat.{0}) :
    degSystem.GlobalSections (pres B) degPt_isTerminal where
  gamma := (secEquiv (pres B)).functor ⋙ degSystem.push (degPt_isTerminal.from _)
  gammaRight := (degSystem.sections.map (degPt_isTerminal.from _).op.toLoc).toFunctor ⋙
    (secEquiv (pres B)).inverse
  adj := (secEquiv (pres B)).toAdjunction.comp (degSystem.adj _)
  evalGammaRight _ := NatIso.ofComponents
    (fun V => eqToIso (funext fun _ => congrArg V (Subsingleton.elim (α := PUnit.{1}) _ _)))
    fun _ => degHom_eq _ _
  evalGammaRight_evalTrans _ _ := degHom_eq _ _

end

end CategoryTheory.PushforwardSystem.Sanity

namespace CategoryTheory.Pretriangulated.ClosedColocalization.Sanity

variable {𝒜 : Type u₁} {ℬ : Type u₂} [Category.{v₁} 𝒜] [Category.{v₂} ℬ]
  [HasZeroObject 𝒜] [HasShift 𝒜 ℤ] [Preadditive 𝒜] [∀ n : ℤ, (shiftFunctor 𝒜 n).Additive]
  [Pretriangulated 𝒜] [HasZeroObject ℬ] [HasShift ℬ ℤ] [Preadditive ℬ]
  [∀ n : ℤ, (shiftFunctor ℬ n).Additive] [Pretriangulated ℬ] (D : ClosedColocalization 𝒜 ℬ)

/-- `ι^! ȷ_* ≃ 0`: objects extended from the open part have no part on the reducible locus.
Catalogue: rt-con-functor-3. -/
theorem isZero_iotaShriek_extend (G : ℬ) : IsZero (D.iotaShriek.obj (D.extend.obj G)).obj := by
  have hR := D.adj.fullyFaithfulROfIsIsoCounit
  have := hR.full
  have := hR.faithful
  have := D.adj.isIso_unit_app_of_iso (Iso.refl (D.extend.obj G))
  exact (Triangle.isZero₁_iff_isIso₂ _ (D.distinguished _)).2 this

/-- The composite `ι ι^! F → F → ȷ_* ȷ^* F` is zero.
Catalogue: rt-con-functor-3. -/
theorem counit_comp_unit (F : 𝒜) : D.counit.app F ≫ D.adj.unit.app F = 0 :=
  comp_distTriang_mor_zero₁₂ _ (D.distinguished F)

/-- On the reducible locus (`ȷ^* F ≃ 0`) the counit `ι ι^! F → F` is an isomorphism.
Catalogue: rt-con-functor-3. -/
theorem isIso_counit_of_isZero (F : 𝒜) (hF : IsZero (D.restrict.obj F)) :
    IsIso (D.counit.app F) := by
  have : D.extend.IsRightAdjoint := ⟨_, ⟨D.adj⟩⟩
  have h3 : IsZero (D.extend.obj (D.restrict.obj F)) :=
    (IsTerminal.isTerminalObj (G := D.extend) (l := hF.isTerminal)).isZero
  exact (Triangle.isZero₃_iff_isIso₁ _ (D.distinguished F)).1 h3

/-- For `G ∈ 𝒜_red`, composition with the counit `ι ι^! F → F` is a bijection
`Hom(G, ι^! F) → Hom(G, F)` (injectivity uses that `𝒜_red` is closed under `[1]`). -/
lemma counit_comp_bijective (G : ObjectProperty.FullSubcategory fun F => IsZero (D.restrict.obj F))
    (F : 𝒜) : Function.Bijective fun g : G ⟶ D.iotaShriek.obj F => g.hom ≫ D.counit.app F := by
  constructor
  · intro g₁ g₂ h
    apply ObjectProperty.hom_ext
    rw [← sub_eq_zero]
    have ha : (g₁.hom - g₂.hom) ≫ D.counit.app F = 0 := by
      rw [Preadditive.sub_comp, sub_eq_zero]
      exact h
    have hZ : IsZero (D.restrict.obj (G.obj⟦(1 : ℤ)⟧)) :=
      ((shiftFunctor ℬ (1 : ℤ)).map_isZero G.property).of_iso
        ((D.restrict.commShiftIso (1 : ℤ)).app G.obj)
    obtain ⟨b, hb⟩ := Triangle.coyoneda_exact₁ _ (D.distinguished F)
      ((g₁.hom - g₂.hom)⟦(1 : ℤ)⟧') (by
        show (g₁.hom - g₂.hom)⟦(1 : ℤ)⟧' ≫ (D.counit.app F)⟦(1 : ℤ)⟧' = 0
        rw [← Functor.map_comp, ha, Functor.map_zero])
    have hb0 : b = 0 := (D.adj.homEquiv _ _).symm.injective (hZ.eq_of_src _ _)
    apply (shiftFunctor 𝒜 (1 : ℤ)).map_injective
    rw [Functor.map_zero]
    exact hb.trans (by rw [hb0, zero_comp]; rfl)
  · intro f
    have : Subsingleton (G.obj ⟶ D.extend.obj (D.restrict.obj F)) :=
      ⟨fun _ _ => (D.adj.homEquiv _ _).symm.injective (G.property.eq_of_src _ _)⟩
    obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ (D.distinguished F) f
      (Subsingleton.elim (α := G.obj ⟶ D.extend.obj (D.restrict.obj F)) _ _)
    exact ⟨ObjectProperty.homMk g, hg.symm⟩

/-- `ι ⊣ ι^!`: `ι^!` is right adjoint to the embedding `𝒜_red ⊂ 𝒜`, with counit `ι ι^! → Id`.
Catalogue: rt-con-functor-3. -/
theorem exists_adjunction_iota_iotaShriek :
    ∃ adj : ObjectProperty.ι (fun F => IsZero (D.restrict.obj F)) ⊣ D.iotaShriek,
      adj.counit = D.counit := by
  let e := fun G F => Equiv.ofBijective _ (counit_comp_bijective D G F)
  refine ⟨Adjunction.mkOfHomEquiv
    { homEquiv := fun G F => (e G F).symm
      homEquiv_naturality_left_symm := fun f g => by
        simp only [ObjectProperty.ι_obj, Functor.id_obj, Equiv.symm_symm,
          Equiv.ofBijective_apply, ObjectProperty.FullSubcategory.comp_hom, Category.assoc,
          ObjectProperty.ι_map, e]
      homEquiv_naturality_right := fun {G F F'} f g => (e G F').injective (by
        rw [Equiv.apply_symm_apply]
        simp only [e, Equiv.ofBijective_apply, ObjectProperty.FullSubcategory.comp_hom,
          Category.assoc]
        have := D.counit.naturality g
        simp only [Functor.comp_map, ObjectProperty.ι_map, Functor.id_map] at this
        rw [this, ← Category.assoc]
        exact congrArg (· ≫ g) ((Equiv.ofBijective _ (counit_comp_bijective D G F)).apply_symm_apply
          f).symm) }, ?_⟩
  ext F
  simp only [Functor.comp_obj, ObjectProperty.ι_obj, Functor.id_obj, Adjunction.mkOfHomEquiv,
    Equiv.invFun_as_coe, Equiv.symm_symm, Equiv.ofBijective_apply,
    ObjectProperty.FullSubcategory.id_hom, Category.id_comp, Adjunction.mk'_counit, e]

end CategoryTheory.Pretriangulated.ClosedColocalization.Sanity

