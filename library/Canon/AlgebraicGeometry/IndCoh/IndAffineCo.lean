import Canon.AlgebraicGeometry.IndCoh.ShriekPullback
import Canon.AlgebraicGeometry.Prestack.Descent
import Canon.CategoryTheory.Presentable.DGCategory.Totalization
import Canon.AlgebraicGeometry.Prestack.SheafOfCategories

universe w w' v u v' u' v₁ u₁ v₂ u₂

open CategoryTheory Limits Opposite
open scoped CategoryTheory.Bicategory

namespace CategoryTheory.PushforwardSystem

variable {𝒞 : Type u} [Category.{v} 𝒞] (P : PushforwardSystem.{v, u, v', u'} 𝒞)
  {I : Type w} [Category.{w'} I]

/-- `QCoh^co(Y) = colim_i QCoh(Y_i)` along the pushforwards `(f_{ij})_*`, for `Y` presented
by a diagram `X : I ⥤ 𝒞` of affines, as the limit of the right adjoints `(f_{ij})^⋆`: systems
`F_i ∈ QCoh(Y_i)` with isomorphisms `(f_{ij})^⋆ F_j ≅ F_i`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §D.5.1, formula (D.7).
Catalogue: rt-con-co-sheaf-categories-functor-y-qcoh-co-∞-ind-affine-ind-schem. -/
abbrev coCategory (X : I ⥤ 𝒞) : Type _ :=
  Pseudofunctor.Tot (X.op.toPseudofunctor.comp P.sections)

/-- The projection `i^⋆ : QCoh^co(Y) → QCoh(Y_i)`, `F ↦ F_i`, right adjoint of the
insertion `i_*`; the evaluation `Pseudofunctor.Tot.eval` at `op i`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §D.5.1, formula (D.7).
Catalogue: rt-con-co-sheaf-categories-functor-y-qcoh-co-∞-ind-affine-ind-schem. -/
abbrev coEval (X : I ⥤ 𝒞) (i : I) :
    P.coCategory X ⥤ (X.op.toPseudofunctor.comp P.sections).obj ⟨op i⟩ :=
  Pseudofunctor.Tot.eval (X.op.toPseudofunctor.comp P.sections) (op i)

/-- The cosimplicial category `QCoh(U•/Y)^⋆` (in `DGCat`) of a cover `u : U → Y`:
`QCoh(U^{i+1}/Y)` in degree `i` and, for `α : [j] → [i]`, the pullback functor `(f^α)^⋆` out of
the degree-`j` category `QCoh(U^{j+1}/Y)`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §6.3.1.
Catalogue: rt-con-co-simplicial-object-qcoh-equivalence-ech-nerve-totalization. -/
noncomputable abbrev cechStar (u : Arrow 𝒞)
    [∀ n : ℕ, HasWidePullback.{0} u.right (fun _ : Fin (n + 1) => u.left) fun _ => u.hom] :
    LocallyDiscrete SimplexCategory ⥤ᵖ Cat.{v', u'} :=
  Pseudofunctor.cech P.sections u

/-- `Tot(QCoh(U•/Y)^⋆)`, the target of the equivalence (6.5) `|QCoh(U•/Y)_*| ≃ Tot(QCoh(U•/Y)^⋆)`.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, §6.3.1.
Catalogue: rt-con-co-simplicial-object-qcoh-equivalence-ech-nerve-totalization. -/
abbrev cechTot (u : Arrow 𝒞)
    [∀ n : ℕ, HasWidePullback.{0} u.right (fun _ : Fin (n + 1) => u.left) fun _ => u.hom] :
    Type _ :=
  Pseudofunctor.Tot (P.cechStar u)

variable (coconn : ∀ c : 𝒞, ℤ → ObjectProperty (P.sections.obj ⟨op c⟩))

/-- `QCoh^co(Y)^{>-∞}`: the `F` with `F_i ∈ QCoh(Y_i)^{≥ n}` for every `i`, for one `n`
(`coconn c n` is `QCoh(c)^{≥ n}`, cohomological indexing).
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §D.5.1, formula (D.7).
Catalogue: rt-con-co-sheaf-categories-functor-y-qcoh-co-∞-ind-affine-ind-schem. -/
def coBoundedBelow (X : I ⥤ 𝒞) : ObjectProperty (P.coCategory X) :=
  fun K => ∃ n : ℤ, ∀ i : I, coconn (X.obj i) n ((P.coEval X i).obj K)

/-- The functor (D.7) `Y ↦ QCoh^co(Y)^{>-∞}`, `f ↦ f_*`, on ind-affine ind-schemes `Y ∈ 𝒴`
presented as `Y = colim X Y`: `f_* ⊣ f^⋆`, `f` on pieces `f_i : Y_i → Y'_{φ(i)}` with
`i^⋆ f^⋆ ≅ f_i^⋆ φ(i)^⋆` compatible with the transition maps, `(𝟙)_* ≅ 𝟭`, `(f ≫ g)_* ≅ g_* f_*`
with the unit and associativity laws of a pseudofunctor, `f_*` preserving `>-∞`. The compositors
are the canonical isomorphisms: a comparison arrow `i ⟶ φ_𝟙(i)` and a comparison cospan
`φ_g(φ_f(i)) ⟶ k ⟵ φ_{f ≫ g}(i)` over the pieces (no arrow between `φ_g(φ_f(i))` and
`φ_{f ≫ g}(i)` is required: a fixed direction would fail for `0 = e_k ≫ (· - e_k) : pt → 𝔸^∞`
with the `ℕ`-presentation), and the conjugates `(𝟙)^⋆ ≅ 𝟭`, `(f ≫ g)^⋆ ≅ f^⋆ g^⋆`, read through
`pullEval`, are the transitions along them (with `P.sections.mapComp`).
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §D.5.1, formula (D.7).
Catalogue: rt-con-co-sheaf-categories-functor-y-qcoh-co-∞-ind-affine-ind-schem. -/
structure CoFunctor {𝒴 : Type u₁} [Category.{v₁} 𝒴] {ι : 𝒴 → Type w}
    [∀ Y, Category.{w'} (ι Y)] (X : ∀ Y, ι Y ⥤ 𝒞) where
  /-- `f_*`. -/ push {Y Y' : 𝒴} (f : Y ⟶ Y') : P.coCategory (X Y) ⥤ P.coCategory (X Y')
  /-- `f^⋆`. -/ pull {Y Y' : 𝒴} (f : Y ⟶ Y') : P.coCategory (X Y') ⥤ P.coCategory (X Y)
  /-- `f_* ⊣ f^⋆`. -/ adj {Y Y' : 𝒴} (f : Y ⟶ Y') : push f ⊣ pull f
  /-- `φ`. -/ reindex {Y Y' : 𝒴} (f : Y ⟶ Y') : ι Y ⥤ ι Y'
  /-- `f_i`. -/ onPieces {Y Y' : 𝒴} (f : Y ⟶ Y') : X Y ⟶ reindex f ⋙ X Y'
  /-- `i^⋆ f^⋆ ≅ f_i^⋆ φ(i)^⋆`. -/
  pullEval {Y Y' : 𝒴} (f : Y ⟶ Y') (i : ι Y) : pull f ⋙ P.coEval (X Y) i ≅
    P.coEval (X Y') ((reindex f).obj i) ⋙ (P.sections.map ((onPieces f).app i).op.toLoc).toFunctor
  /-- `pullEval` carries the transition `(f^⋆ K)(g)` of `f^⋆ K` along `g : i ⟶ j` to the
  restriction `f_i^⋆ K(φ g)` of the transition of `K`, so that `f^⋆` is the restriction along
  `(φ, f_i)`, not only componentwise. -/
  pullEval_evalTrans {Y Y' : 𝒴} (f : Y ⟶ Y') {i j : ι Y} (g : i ⟶ j) (K : P.coCategory (X Y')) :
    ((pull f).obj K).obj.map g.op =
      (P.sections.map ((X Y).map g).op.toLoc).toFunctor.map ((pullEval f j).hom.app K) ≫
        (Cat.Hom.toNatIso (P.sections.mapComp ((onPieces f).app j).op.toLoc
          ((X Y).map g).op.toLoc)).inv.app _ ≫
        eqToHom (by
          rw [← Quiver.Hom.comp_toLoc, ← Quiver.Hom.comp_toLoc, ← op_comp, ← op_comp,
            (onPieces f).naturality g]
          rfl) ≫
        (Cat.Hom.toNatIso (P.sections.mapComp ((X Y').map ((reindex f).map g)).op.toLoc
          ((onPieces f).app i).op.toLoc)).hom.app _ ≫
        (P.sections.map ((onPieces f).app i).op.toLoc).toFunctor.map
          (K.obj.map ((reindex f).map g).op) ≫
        (pullEval f i).inv.app K
  /-- `(𝟙_Y)_* ≅ 𝟭`. -/
  pushId (Y : 𝒴) : push (𝟙 Y) ≅ 𝟭 _
  /-- `(f ≫ g)_* ≅ g_* f_*`. -/
  pushComp {Y Y' Y'' : 𝒴} (f : Y ⟶ Y') (g : Y' ⟶ Y'') : push (f ≫ g) ≅ push f ⋙ push g
  /-- Associativity of `pushComp` (`map₂_associator` of a pseudofunctor). -/
  pushComp_assoc {Y₀ Y₁ Y₂ Y₃ : 𝒴} (f : Y₀ ⟶ Y₁) (g : Y₁ ⟶ Y₂) (h : Y₂ ⟶ Y₃) :
    (pushComp (f ≫ g) h).hom ≫ Functor.whiskerRight (pushComp f g).hom (push h) ≫
      (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (push f) (pushComp g h).inv ≫
        (pushComp f (g ≫ h)).inv = eqToHom (by rw [Category.assoc])
  /-- Left unit law of `pushId`, `pushComp` (`map₂_left_unitor` of a pseudofunctor). -/
  pushComp_id_left {Y Y' : 𝒴} (f : Y ⟶ Y') :
    (pushComp (𝟙 Y) f).hom ≫ Functor.whiskerRight (pushId Y).hom (push f) ≫
      (Functor.leftUnitor _).hom = eqToHom (by rw [Category.id_comp])
  /-- Right unit law of `pushId`, `pushComp` (`map₂_right_unitor` of a pseudofunctor). -/
  pushComp_id_right {Y Y' : 𝒴} (f : Y ⟶ Y') :
    (pushComp f (𝟙 Y')).hom ≫ Functor.whiskerLeft (push f) (pushId Y').hom ≫
      (Functor.rightUnitor _).hom = eqToHom (by rw [Category.comp_id])
  /-- The realisation `(𝟭, 𝟙)` of `𝟙 Y` against the stored one: `i ⟶ φ_𝟙(i)` in `ι Y`. -/
  reindexId (Y : 𝒴) (i : ι Y) : i ⟶ (reindex (𝟙 Y)).obj i
  /-- `reindexId` is compatible with `onPieces`: `(𝟙_Y)_i = X(i ⟶ φ_𝟙(i))`. -/
  onPieces_id (Y : 𝒴) (i : ι Y) : (onPieces (𝟙 Y)).app i = (X Y).map (reindexId Y i)
  /-- The common index `k` in `ι Y''` through which the composite realisation
  `(φ_g φ_f, g_{φ_f(i)} f_i)` of `f ≫ g` and the stored one are compared. -/
  reindexCompIndex {Y Y' Y'' : 𝒴} (f : Y ⟶ Y') (g : Y' ⟶ Y'') (i : ι Y) : ι Y''
  /-- The leg `a : φ_g(φ_f(i)) ⟶ k` of the comparison cospan. -/
  reindexCompLeft {Y Y' Y'' : 𝒴} (f : Y ⟶ Y') (g : Y' ⟶ Y'') (i : ι Y) :
    (reindex g).obj ((reindex f).obj i) ⟶ reindexCompIndex f g i
  /-- The leg `b : φ_{f ≫ g}(i) ⟶ k` of the comparison cospan. -/
  reindexCompRight {Y Y' Y'' : 𝒴} (f : Y ⟶ Y') (g : Y' ⟶ Y'') (i : ι Y) :
    (reindex (f ≫ g)).obj i ⟶ reindexCompIndex f g i
  /-- The cospan is compatible with `onPieces`: `f_i ≫ g_{φ_f(i)} ≫ X''(a) = (f ≫ g)_i ≫ X''(b)`. -/
  onPieces_comp {Y Y' Y'' : 𝒴} (f : Y ⟶ Y') (g : Y' ⟶ Y'') (i : ι Y) :
    (onPieces f).app i ≫ (onPieces g).app ((reindex f).obj i) ≫
      (X Y'').map (reindexCompLeft f g i) =
      (onPieces (f ≫ g)).app i ≫ (X Y'').map (reindexCompRight f g i)
  /-- `pushId` is the canonical `(𝟙_Y)_* ≅ 𝟭`: its conjugate `(𝟙_Y)^⋆ ≅ 𝟭`, read through
  `pullEval` at `i`, is the transition of `K` along `reindexId`. -/
  pushId_eval (Y : 𝒴) (i : ι Y) (K : P.coCategory (X Y)) :
    (P.coEval (X Y) i).map
        ((conjugateIsoEquiv (adj (𝟙 Y)) Adjunction.id (pushId Y).symm).hom.app K) =
      (pullEval (𝟙 Y) i).hom.app K ≫ eqToHom (by rw [onPieces_id]; rfl) ≫
        K.obj.map (reindexId Y i).op
  /-- `pushComp` is the canonical `(f ≫ g)_* ≅ g_* f_*`: its conjugate
  `(f ≫ g)^⋆ ≅ f^⋆ g^⋆`, read through `pullEval` at `i`, is assembled from `P.sections.mapComp`,
  the inverse transition of `K` along `reindexCompRight` and its transition along
  `reindexCompLeft`. -/
  pushComp_eval {Y Y' Y'' : 𝒴} (f : Y ⟶ Y') (g : Y' ⟶ Y'') (i : ι Y)
    (K : P.coCategory (X Y'')) :
    (P.coEval (X Y) i).map ((conjugateIsoEquiv (adj (f ≫ g)) ((adj f).comp (adj g))
        (pushComp f g).symm).hom.app K) =
      (pullEval (f ≫ g) i).hom.app K ≫
        (P.sections.map ((onPieces (f ≫ g)).app i).op.toLoc).toFunctor.map
          (@inv _ _ _ _ (K.obj.map (reindexCompRight f g i).op)
            (K.property (reindexCompRight f g i).op)) ≫
        (Cat.Hom.toNatIso (P.sections.mapComp ((X Y'').map (reindexCompRight f g i)).op.toLoc
          ((onPieces (f ≫ g)).app i).op.toLoc)).inv.app _ ≫
        eqToHom (by
          rw [← Quiver.Hom.comp_toLoc, ← Quiver.Hom.comp_toLoc, ← op_comp, ← op_comp,
            ← onPieces_comp f g i]) ≫
        (Cat.Hom.toNatIso (P.sections.mapComp
          ((onPieces g).app ((reindex f).obj i) ≫ (X Y'').map (reindexCompLeft f g i)).op.toLoc
          ((onPieces f).app i).op.toLoc)).hom.app _ ≫
        (P.sections.map ((onPieces f).app i).op.toLoc).toFunctor.map
          ((Cat.Hom.toNatIso (P.sections.mapComp ((X Y'').map (reindexCompLeft f g i)).op.toLoc
            ((onPieces g).app ((reindex f).obj i)).op.toLoc)).hom.app _ ≫
          (P.sections.map ((onPieces g).app ((reindex f).obj i)).op.toLoc).toFunctor.map
            (K.obj.map (reindexCompLeft f g i).op) ≫
          (pullEval g ((reindex f).obj i)).inv.app K) ≫
        (pullEval f i).inv.app ((pull g).obj K)
  /-- `f_*` preserves `QCoh^co^{>-∞}`. -/
  push_boundedBelow {Y Y' : 𝒴} (f : Y ⟶ Y') (K : P.coCategory (X Y)) :
    P.coBoundedBelow coconn (X Y) K → P.coBoundedBelow coconn (X Y') ((push f).obj K)

/-- The value `f_* : QCoh^co(Y)^{>-∞} → QCoh^co(Y')^{>-∞}` of (D.7) on `f : Y → Y'`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §D.5.1, formula (D.7).
Catalogue: rt-con-co-sheaf-categories-functor-y-qcoh-co-∞-ind-affine-ind-schem. -/
def CoFunctor.pushBoundedBelow {𝒴 : Type u₁} [Category.{v₁} 𝒴] {ι : 𝒴 → Type w}
    [∀ Y, Category.{w'} (ι Y)] {X : ∀ Y, ι Y ⥤ 𝒞} (F : P.CoFunctor coconn X) {Y Y' : 𝒴}
    (f : Y ⟶ Y') : (P.coBoundedBelow coconn (X Y)).FullSubcategory ⥤
      (P.coBoundedBelow coconn (X Y')).FullSubcategory :=
  ObjectProperty.lift _ ((P.coBoundedBelow coconn (X Y)).ι ⋙ F.push f)
    fun K => F.push_boundedBelow f K.obj K.property

section Pseudofunctor

variable {𝒴 : Type u₁} [Category.{v₁} 𝒴] {ι : 𝒴 → Type w} [∀ Y, Category.{w'} (ι Y)]
  {X : ∀ Y, ι Y ⥤ 𝒞} (F : P.CoFunctor coconn X)

/-- `(𝟙_Y)_* ≅ 𝟭` on `QCoh^co(Y)^{>-∞}`, restricted from `pushId`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §D.5.1, formula (D.7).
Catalogue: rt-con-co-sheaf-categories-functor-y-qcoh-co-∞-ind-affine-ind-schem. -/
def CoFunctor.pushBoundedBelowId (Y : 𝒴) : CoFunctor.pushBoundedBelow P coconn F (𝟙 Y) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun K => ObjectProperty.isoMk _ ((F.pushId Y).app K.obj))
    fun φ => ObjectProperty.hom_ext _ ((F.pushId Y).hom.naturality φ.hom)

/-- `(f ≫ g)_* ≅ g_* f_*` on `QCoh^co(-)^{>-∞}`, restricted from `pushComp`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §D.5.1, formula (D.7).
Catalogue: rt-con-co-sheaf-categories-functor-y-qcoh-co-∞-ind-affine-ind-schem. -/
def CoFunctor.pushBoundedBelowComp {Y Y' Y'' : 𝒴} (f : Y ⟶ Y') (g : Y' ⟶ Y'') :
    CoFunctor.pushBoundedBelow P coconn F (f ≫ g) ≅
      CoFunctor.pushBoundedBelow P coconn F f ⋙ CoFunctor.pushBoundedBelow P coconn F g :=
  NatIso.ofComponents (fun K => ObjectProperty.isoMk _ ((F.pushComp f g).app K.obj))
    fun φ => ObjectProperty.hom_ext _ ((F.pushComp f g).hom.naturality φ.hom)

/-- The functor (D.7) `Y ↦ QCoh^co(Y)^{>-∞}`, `f ↦ f_*`, as a pseudofunctor
`LocallyDiscrete 𝒴 ⥤ᵖ Cat`, with `mapId`, `mapComp` restricted from `pushId`, `pushComp`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §D.5.1, formula (D.7).
Catalogue: rt-con-co-sheaf-categories-functor-y-qcoh-co-∞-ind-affine-ind-schem. -/
def CoFunctor.toPseudofunctor : LocallyDiscrete 𝒴 ⥤ᵖ Cat :=
  LocallyDiscrete.mkPseudofunctor
    (fun Y => Cat.of (P.coBoundedBelow coconn (X Y)).FullSubcategory)
    (fun f => (CoFunctor.pushBoundedBelow P coconn F f).toCatHom)
    (fun Y => Cat.Hom.isoMk (CoFunctor.pushBoundedBelowId P coconn F Y))
    (fun f g => Cat.Hom.isoMk (CoFunctor.pushBoundedBelowComp P coconn F f g))
    (fun {Y₀ _ _ Y₃} f g h => by
      ext K
      apply ObjectProperty.hom_ext
      have e {a b : Y₀ ⟶ Y₃} (hab : a = b) :
          ((eqToHom (congrArg (fun a => (CoFunctor.pushBoundedBelow P coconn F a).toCatHom)
            hab)).toNatTrans.app K).hom = (eqToHom (congrArg F.push hab)).app K.obj := by
        subst hab
        rfl
      exact (congr_app (F.pushComp_assoc f g h) K.obj).trans (e (Category.assoc f g h)).symm)
    (fun {Y Y'} f => by
      ext K
      apply ObjectProperty.hom_ext
      have e {a b : Y ⟶ Y'} (hab : a = b) :
          ((eqToHom (congrArg (fun a => (CoFunctor.pushBoundedBelow P coconn F a).toCatHom)
            hab)).toNatTrans.app K).hom = (eqToHom (congrArg F.push hab)).app K.obj := by
        subst hab
        rfl
      exact (congr_app (F.pushComp_id_left f) K.obj).trans (e (Category.id_comp f)).symm)
    (fun {Y Y'} f => by
      ext K
      apply ObjectProperty.hom_ext
      have e {a b : Y ⟶ Y'} (hab : a = b) :
          ((eqToHom (congrArg (fun a => (CoFunctor.pushBoundedBelow P coconn F a).toCatHom)
            hab)).toNatTrans.app K).hom = (eqToHom (congrArg F.push hab)).app K.obj := by
        subst hab
        rfl
      exact (congr_app (F.pushComp_id_right f) K.obj).trans (e (Category.comp_id f)).symm)

end Pseudofunctor

/-- `Γ(Y, -) = p_* : QCoh^co(Y) → Vect = QCoh(pt)`, `p : Y → pt` (`pt` terminal), with its right
adjoint `p^⋆`, the restriction along the cone `(p_i : Y_i → pt)`: `i^⋆ p^⋆ ≅ p_i^⋆`, compatible
with the transition maps (`(X g)^⋆ p_j^⋆ ≅ (p_j ∘ X g)^⋆ = p_i^⋆` for `g : i ⟶ j`).
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §D.7.6.
Catalogue: rt-con-comonad-m-y-associated-global-sections-ind-affine-ind-scheme. -/
structure GlobalSections (X : I ⥤ 𝒞) {pt : 𝒞} (hpt : IsTerminal pt) where
  /-- `Γ(Y, -)`. -/ gamma : P.coCategory X ⥤ P.sections.obj ⟨op pt⟩
  /-- `p^⋆`. -/ gammaRight : P.sections.obj ⟨op pt⟩ ⥤ P.coCategory X
  /-- `Γ(Y, -) ⊣ p^⋆`. -/ adj : gamma ⊣ gammaRight
  /-- `i^⋆ p^⋆ ≅ p_i^⋆` for `p_i : Y_i → pt`. -/
  evalGammaRight (i : I) :
    gammaRight ⋙ P.coEval X i ≅ (P.sections.map (hpt.from (X.obj i)).op.toLoc).toFunctor
  /-- `evalGammaRight` carries the transition `(p^⋆ V)(g)` of `p^⋆ V` along `g : i ⟶ j` to the
  canonical `(X g)^⋆ p_j^⋆ V ≅ (p_j ∘ X g)^⋆ V = p_i^⋆ V`, so that `p^⋆` is the restriction along
  the cone `(p_i)`, not only componentwise. -/
  evalGammaRight_evalTrans {i j : I} (g : i ⟶ j) (V : P.sections.obj ⟨op pt⟩) :
    (gammaRight.obj V).obj.map g.op =
      (P.sections.map (X.map g).op.toLoc).toFunctor.map ((evalGammaRight j).hom.app V) ≫
        (Cat.Hom.toNatIso (P.sections.mapComp (hpt.from (X.obj j)).op.toLoc
          (X.map g).op.toLoc)).inv.app V ≫
        eqToHom (by
          rw [← Quiver.Hom.comp_toLoc, ← op_comp, hpt.hom_ext (X.map g ≫ hpt.from (X.obj j))
            (hpt.from (X.obj i))]) ≫
        (evalGammaRight i).inv.app V

/-- The comonad `M_Y = Γ(Y, -) ∘ p^⋆` on `Vect` of the adjunction `Γ(Y, -) ⊣ p^⋆`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture II: Kac–Moody localization
and the FLE, §D.7.6.
Catalogue: rt-con-comonad-m-y-associated-global-sections-ind-affine-ind-scheme. -/
def GlobalSections.comonad {X : I ⥤ 𝒞} {pt : 𝒞} {hpt : IsTerminal pt}
    (G : P.GlobalSections X hpt) : Comonad (P.sections.obj ⟨op pt⟩) :=
  G.adj.toComonad

end CategoryTheory.PushforwardSystem

namespace CategoryTheory.Pretriangulated

/-- `ι^! : 𝒜 → 𝒜_red`, right adjoint of `𝒜_red = {F | ȷ^* F ≃ 0} ⊂ 𝒜` for an open embedding `ȷ`
(`ȷ^* ⊣ ȷ_*` with `ȷ^*` triangulated, `ȷ_*` fully faithful), with the fibre triangle
`ι^! F → F → ȷ_* ȷ^* F → ι^! F[1]` of the unit: `ι^! ≃ Fib(Id → ȷ_* ȷ^*)`.
See more: Gaitsgory et al., Proof of the geometric Langlands conjecture V: the multiplicity one
theorem, §1.3.2, unnumbered.
Catalogue: rt-con-functor-3. -/
structure ClosedColocalization (𝒜 : Type u₁) (ℬ : Type u₂) [Category.{v₁} 𝒜] [Category.{v₂} ℬ]
    [HasZeroObject 𝒜] [HasShift 𝒜 ℤ] [Preadditive 𝒜] [∀ n : ℤ, (shiftFunctor 𝒜 n).Additive]
    [Pretriangulated 𝒜] [HasZeroObject ℬ] [HasShift ℬ ℤ] [Preadditive ℬ]
    [∀ n : ℤ, (shiftFunctor ℬ n).Additive] [Pretriangulated ℬ] where
  /-- `ȷ^*`. -/ restrict : 𝒜 ⥤ ℬ
  /-- `ȷ^*` commutes with the shifts. -/ [commShift : restrict.CommShift ℤ]
  /-- `ȷ^*` is triangulated. -/ [isTriangulated : restrict.IsTriangulated]
  /-- `ȷ_*`. -/ extend : ℬ ⥤ 𝒜
  /-- `ȷ^* ⊣ ȷ_*`. -/ adj : restrict ⊣ extend
  /-- `ȷ_*` is fully faithful: the counit `ȷ^* ȷ_* ≅ Id` is invertible. -/
  [isIso_counit : IsIso adj.counit]
  /-- `ι^!`. -/ iotaShriek : 𝒜 ⥤ ObjectProperty.FullSubcategory fun F => IsZero (restrict.obj F)
  /-- `ι ι^! → Id`. -/ counit : iotaShriek ⋙ ObjectProperty.ι _ ⟶ 𝟭 𝒜
  /-- The connecting map `ȷ_* ȷ^* F → ι^! F[1]` of the fibre triangle. -/
  connecting (F : 𝒜) : extend.obj (restrict.obj F) ⟶ (iotaShriek.obj F).obj⟦(1 : ℤ)⟧
  /-- The fibre triangle `ι ι^! F → F → ȷ_* ȷ^* F → ι ι^! F[1]` is distinguished. -/
  distinguished (F : 𝒜) :
    Triangle.mk (counit.app F) (adj.unit.app F) (connecting F) ∈ distTriang 𝒜
attribute [instance] ClosedColocalization.isIso_counit ClosedColocalization.commShift
  ClosedColocalization.isTriangulated

end CategoryTheory.Pretriangulated
