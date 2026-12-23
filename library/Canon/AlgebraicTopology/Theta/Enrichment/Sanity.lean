import Canon.AlgebraicTopology.Theta.Enrichment
import Canon.Lemmas.ComplementaryLemmas.IdentityMarkedNerve
import Canon.Lemmas.ComplementaryLemmas.ThetaSets.InvertibleCells
import Mathlib.AlgebraicTopology.SimplicialSet.NerveCodiscrete
import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.CategoryTheory.Monad.Types

section

universe u

open CategoryTheory Limits Opposite Simplicial

namespace CategoryTheory

namespace GlobularSet

variable {n : ℕ} {X Y : GlobularSet n}

/-- `n`-bijective maps of `n`-globular sets are exactly the isomorphisms.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.60.
Catalogue: qt-def-k-bijective-map-of-globular-sets. -/
theorem kBijective_self_iff_isIso (f : X ⟶ Y) : kBijective n f ↔ IsIso f := by
  constructor
  · intro h
    have : ∀ c, IsIso (f.app c) := fun c =>
      (isIso_iff_bijective _).2 (h c.unop.dim c.unop.le c.unop.le)
    exact NatIso.isIso_of_isIso_app f
  · intro _ m hm _
    exact (isIso_iff_bijective _).1 inferInstance

/-- `0`-bijective means bijective on objects (`0`-cells).
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.60.
Catalogue: qt-def-k-bijective-map-of-globular-sets. -/
theorem kBijective_zero_iff (f : X ⟶ Y) :
    kBijective 0 f ↔ Function.Bijective (f.app (op ⟨0, Nat.zero_le n⟩)) :=
  ⟨fun h => h 0 (Nat.zero_le n) le_rfl, fun h m hm hm0 => by
    obtain rfl : m = 0 := Nat.le_zero.1 hm0
    exact h⟩

/-- `0`-injective means injective on `0`-cells: the `(−1)`-bijectivity condition is vacuous.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.60.
Catalogue: qt-def-k-injective-map-of-globular-sets. -/
theorem kInjective_zero_iff (f : X ⟶ Y) :
    kInjective 0 (Nat.zero_le n) f ↔ Function.Injective (f.app (op ⟨0, Nat.zero_le n⟩)) :=
  ⟨fun h => h.2, fun h => ⟨fun m _ hm => absurd hm (Nat.not_lt_zero m), h⟩⟩

/-- `(k + 1)`-injective means `k`-bijective and injective on `(k + 1)`-cells.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.60.
Catalogue: qt-def-k-injective-map-of-globular-sets. -/
theorem kInjective_succ_iff (k : ℕ) (hk : k + 1 ≤ n) (f : X ⟶ Y) :
    kInjective (k + 1) hk f ↔ kBijective k f ∧ Function.Injective (f.app (op ⟨k + 1, hk⟩)) :=
  ⟨fun h => ⟨fun m hm hmk => h.1 m hm (Nat.lt_succ_of_le hmk), h.2⟩,
    fun h => ⟨fun m hm hmk => h.1 m hm (Nat.le_of_lt_succ hmk), h.2⟩⟩

/-- A `(k + 1)`-surjective map is `k`-bijective.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.60.
Catalogue: qt-def-k-surjective-map-of-globular-sets. -/
theorem kBijective_of_kSurjective_succ (k : ℕ) (hk : k + 1 ≤ n) (f : X ⟶ Y)
    (h : kSurjective (k + 1) hk f) : kBijective k f :=
  fun m hm hmk => h.1 m hm (Nat.lt_succ_of_le hmk)

/-- A map is `k`-injective and `k`-surjective exactly when it is `k`-bijective.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.60.
Catalogue: qt-def-k-surjective-map-of-globular-sets. -/
theorem kInjective_and_kSurjective_iff (k : ℕ) (hk : k ≤ n) (f : X ⟶ Y) :
    kInjective k hk f ∧ kSurjective k hk f ↔ kBijective k f := by
  constructor
  · rintro ⟨hi, hs⟩ m hm hmk
    rcases Nat.lt_or_ge m k with h | h
    · exact hi.1 m hm h
    · obtain rfl : m = k := le_antisymm hmk h
      exact ⟨hi.2, hs.2⟩
  · intro h
    exact ⟨⟨fun m hm hmk => h m hm hmk.le, (h k hk le_rfl).1⟩,
      ⟨fun m hm hmk => h m hm hmk.le, (h k hk le_rfl).2⟩⟩

/-- `0`-surjective means surjective on `0`-cells: the `(−1)`-bijectivity condition is vacuous.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, Definition 2.60.
Catalogue: qt-def-k-surjective-map-of-globular-sets. -/
theorem kSurjective_zero_iff (f : X ⟶ Y) :
    kSurjective 0 (Nat.zero_le n) f ↔ Function.Surjective (f.app (op ⟨0, Nat.zero_le n⟩)) :=
  ⟨fun h => h.2, fun h => ⟨fun m _ hm => absurd hm (Nat.not_lt_zero m), h⟩⟩

end GlobularSet

/-- The identity monad preserves every class of maps.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, p. 139, prose.
Catalogue: qt-def-a-monad-preserving-a-class-of-maps. -/
theorem Monad.id_preservesMorphismProperty {C : Type*} [Category C] (P : MorphismProperty C) :
    (Monad.id C).PreservesMorphismProperty P :=
  fun _ _ _ h => h

/-- The `Option` monad on `Type` does not preserve the maps with empty source (though it
reflects them vacuously): `∅ → ∗` goes to `Option ∅ → Option ∗`.
See more: Schommer-Pries, The classification of two-dimensional extended TQFTs, p. 139, prose.
Catalogue: qt-def-a-monad-preserving-a-class-of-maps. -/
theorem not_preservesMorphismProperty_option :
    ¬ (ofTypeMonad (Option : Type → Type)).PreservesMorphismProperty
      (fun (X : Type) _ _ => IsEmpty X) :=
  fun h => (h (TypeCat.ofHom (Empty.elim : Empty → Unit))
    (inferInstanceAs (IsEmpty Empty))).false (none : Option Empty)

/-- In any localisation `W.Q`, there is at most one map into the image of a terminal object
(`Q` lifts the natural transformation `𝟭 ⟶ const Z`).
See more: Ayala–Francis, The cobordism hypothesis, §5.1, equation (21), p. 30.
Catalogue: qt-def-pointed-self-enrichment-of-pointed-n-k-categories-via-smash. -/
theorem MorphismProperty.subsingleton_Q_hom_of_isTerminal {C : Type*} [Category C]
    (W : MorphismProperty C) {Z : C} (hZ : IsTerminal Z) (X : C) :
    Subsingleton (W.Q.obj X ⟶ W.Q.obj Z) := by
  let τ : W.Q ⟶ W.Q ⋙ (Functor.const W.Localization).obj (W.Q.obj Z) :=
    { app X := W.Q.map (hZ.from X)
      naturality X Y f := by
        dsimp
        rw [Category.comp_id, ← Functor.map_comp, hZ.hom_ext (f ≫ hZ.from Y) (hZ.from X)] }
  let α := Localization.liftNatTrans W.Q W W.Q (W.Q ⋙ (Functor.const _).obj (W.Q.obj Z))
    (𝟭 _) ((Functor.const _).obj (W.Q.obj Z)) τ
  have hα : ∀ Y, α.app (W.Q.obj Y) = W.Q.map (hZ.from Y) := fun Y => by
    simp only [Functor.id_obj, Functor.const_obj_obj, Localization.liftNatTrans_app,
      Functor.comp_obj, Localization.Lifting.id_iso, Functor.rightUnitor_hom_app,
      Localization.Lifting.compLeft_iso, Iso.refl_inv, NatTrans.id_app, Category.comp_id,
      Category.id_comp, α, τ]
  have key : ∀ f : W.Q.obj X ⟶ W.Q.obj Z, f = W.Q.map (hZ.from X) := fun f => by
    have := α.naturality f
    dsimp at this
    rw [hα, hα, hZ.hom_ext (hZ.from Z) (𝟙 Z), Functor.map_id, Category.comp_id,
      Category.comp_id] at this
    exact this
  exact ⟨fun f g => (key f).trans (key g).symm⟩

namespace NFoldSimplicialObject

variable (n : ℕ)

/-- The zero pointed n-fold space `(∗, id)`.
See more: Ayala–Francis, The cobordism hypothesis, §5.1, equation (21), p. 30.
Catalogue: qt-def-pointed-self-enrichment-of-pointed-n-k-categories-via-smash. -/
noncomputable abbrev pointedZero : Under (⊤_ (NFoldSimplicialObject n DeltaGenerated.{u})) :=
  Under.mk (𝟙 _)

/-- The zero pointed n-fold space is terminal among pointed n-fold spaces.
See more: Ayala–Francis, The cobordism hypothesis, §5.1, equation (21), p. 30.
Catalogue: qt-def-pointed-self-enrichment-of-pointed-n-k-categories-via-smash. -/
noncomputable def isTerminalPointedZero : IsTerminal (pointedZero.{u} n) :=
  IsTerminal.ofUniqueHom (fun X => Under.homMk (terminal.from X.right) (terminal.hom_ext _ _))
    fun _ _ => Under.UnderMorphism.ext (terminal.hom_ext _ _)

/-- The zero pointed n-fold space is well-pointed: its base point is levelwise an identity.
See more: Ayala–Francis, The cobordism hypothesis, §5.1, equation (21), p. 30.
Catalogue: qt-def-pointed-self-enrichment-of-pointed-n-k-categories-via-smash. -/
theorem isWellPointed_pointedZero : IsWellPointed (pointedZero.{u} n) := fun _ =>
  MorphismProperty.llp_of_isIso _ (𝟙 _)

/-- The zero pointed n-fold space is initial among pointed n-fold spaces.
See more: Ayala–Francis, The cobordism hypothesis, §5.1, equation (21), p. 30.
Catalogue: qt-def-pointed-self-enrichment-of-pointed-n-k-categories-via-smash. -/
noncomputable def isInitialPointedZero : IsInitial (pointedZero.{u} n) :=
  Under.mkIdInitial

end NFoldSimplicialObject

namespace Theta

open ComplementaryLemmas.ThetaSets

variable {n : ℕ}

/-- The terminal `Θ_{n+1}`-set is an `(n + 1)`-quasicategory.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §26.4, unnumbered.
Catalogue: qt-con-n-quasicategory-ara. -/
theorem isQuasicategory_terminal : IsQuasicategory n (⊤_ ((Theta (n + 1))ᵒᵖ ⥤ Type)) :=
  fun _ _ _ _ _ _ => ⟨terminal.from _, terminal.hom_ext _ _⟩

/-- An `(n + 1)`-quasicategory satisfies the Segal condition strictly: it extends along the
Segal map of every Segal covering square.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §26.4, unnumbered.
Catalogue: qt-con-n-quasicategory-ara. -/
theorem IsQuasicategory.extend_segalMap {X : (Theta (n + 1))ᵒᵖ ⥤ Type} (hX : IsQuasicategory n X)
    (sq : Square (Theta (n + 1))) (hsq : IsSegalCovering sq)
    (f : pushout (yoneda.map sq.f₁₂) (yoneda.map sq.f₁₃) ⟶ X) : ∃ g, segalMap sq ≫ g = f :=
  hX 0 _ (Or.inl (Or.inl (MorphismProperty.ofHoms.mk ⟨sq, hsq⟩))) f

/-- An `(n + 1)`-quasicategory extends along `J × A ∪ {ε} × B → J × B` for every mono `A → B`.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §26.4, unnumbered.
Catalogue: qt-con-n-quasicategory-ara. -/
theorem IsQuasicategory.extend_endpoint {X : (Theta (n + 1))ᵒᵖ ⥤ Type} (hX : IsQuasicategory n X)
    (ε : Bool) {A B : (Theta (n + 1))ᵒᵖ ⥤ Type} (i : A ⟶ B) [Mono i]
    (f : pushout (Limits.prod.map (𝟙 _) i)
      (Limits.prod.map (intervalMap n fun _ : PUnit => ε) (𝟙 A)) ⟶ X) :
      ∃ g, pushoutProduct (intervalMap n fun _ : PUnit => ε) i ≫ g = f :=
  hX 0 _ (Or.inr (MorphismProperty.ofHoms.mk (ε, ⟨A, B, ⟨i, inferInstance⟩⟩))) f

variable (n) in
/-- The vertex `[0] ∈ Θ_{n+1}`.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §26.4, unnumbered.
Catalogue: qt-con-n-quasicategory-ara. -/
abbrev vertex : Theta (n + 1) := (Theta.horizontal n).obj ⦋0⦌

/-- The vertex `k` of `θ ∈ Θ_{n+1}`.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §26.4, unnumbered.
Catalogue: qt-con-n-quasicategory-ara. -/
def vertexMap (θ : Theta (n + 1)) (k : Fin ((baseFunctor n).obj θ).len.succ) :
    vertex n ⟶ θ :=
  Quiver.Hom.op ⟨(SimplexCategory.const ⦋0⦌ _ k).op,
    fun _ j _ => (isEmpty_nonbase_zero.false j).elim⟩

/-- Maps out of the vertex are determined by their base.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §26.4, unnumbered.
Catalogue: qt-con-n-quasicategory-ara. -/
theorem vertex_hom_ext {θ : Theta (n + 1)} (f g : vertex n ⟶ θ)
    (h : ((baseFunctor n).map f).toOrderHom 0 = ((baseFunctor n).map g).toOrderHom 0) :
    f = g := by
  apply Quiver.Hom.unop_inj
  refine Wreath.Hom.ext' (Quiver.Hom.unop_inj ?_)
    (fun _ j _ _ => (isEmpty_nonbase_zero.false j).elim)
  ext i
  fin_cases i
  exact congrArg Fin.val h

/-- Maps into `J` extend along every map injective on vertices.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §26.4, unnumbered.
Catalogue: qt-con-n-quasicategory-ara. -/
theorem interval_extend {A B : (Theta (n + 1))ᵒᵖ ⥤ Type} (j : A ⟶ B)
    (hj : Function.Injective (j.app (op (vertex n)))) (f : A ⟶ interval n (Codiscrete Bool)) :
    ∃ g : B ⟶ interval n (Codiscrete Bool), j ≫ g = f := by
  classical
  let χ : B.obj (op (vertex n)) → Bool := fun x =>
    if h : ∃ a, j.app _ a = x then Codiscrete.equivFun (f.app _ h.choose) 0 else false
  have hχ : ∀ a, χ (j.app _ a) = Codiscrete.equivFun (f.app _ a) 0 := fun a => by
    have h : ∃ a', j.app _ a' = j.app _ a := ⟨a, rfl⟩
    simp only [χ, dif_pos h, hj h.choose_spec]
  have hv : ∀ {θ θ' : Theta (n + 1)} (φ : θ' ⟶ θ) k,
      vertexMap θ' k ≫ φ = vertexMap θ (((baseFunctor n).map φ).toOrderHom k) :=
    fun _ _ => vertex_hom_ext _ _ rfl
  refine ⟨{ app θ := TypeCat.ofHom fun b => Codiscrete.equivFun.symm
              fun k => χ (B.map (vertexMap θ.unop k).op b)
            naturality θ θ' φ := ?_ }, ?_⟩
  · ext b
    apply Codiscrete.equivFun.injective
    funext k
    change χ (B.map (vertexMap θ'.unop k).op (B.map φ b)) =
      χ (B.map (vertexMap θ.unop (((baseFunctor n).map φ.unop).toOrderHom k)).op b)
    rw [← Functor.map_comp_apply, ← hv φ.unop k, op_comp, Quiver.Hom.op_unop]
  · ext θ a
    apply Codiscrete.equivFun.injective
    funext k
    change χ (B.map (vertexMap θ.unop k).op (j.app θ a)) = Codiscrete.equivFun (f.app θ a) k
    rw [← NatTrans.naturality_apply, hχ, NatTrans.naturality_apply]
    rfl

/-- A map out of a pushout is injective at `c` when its two legs are, and the legs only meet on
the image of the corner.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §26.4, unnumbered.
Catalogue: qt-con-n-quasicategory-ara. -/
theorem injective_app_pushout_desc {W U V Q : (Theta (n + 1))ᵒᵖ ⥤ Type} {f : W ⟶ U}
    {g : W ⟶ V} {a : U ⟶ Q} {b : V ⟶ Q} (w : f ≫ a = g ≫ b) (c : (Theta (n + 1))ᵒᵖ)
    (ha : Function.Injective (a.app c)) (hb : Function.Injective (b.app c))
    (hab : ∀ u v, a.app c u = b.app c v → ∃ x, f.app c x = u ∧ g.app c x = v) :
    Function.Injective ((pushout.desc a b w).app c) := by
  have hP : IsPushout (f.app c) (g.app c) ((pushout.inl f g).app c) ((pushout.inr f g).app c) :=
    (IsPushout.of_hasPushout f g).map ((evaluation _ _).obj c)
  have hl : ∀ u, (pushout.desc a b w).app c ((pushout.inl f g).app c u) = a.app c u := fun u => by
    rw [← NatTrans.comp_app_apply, pushout.inl_desc]
  have hr : ∀ v, (pushout.desc a b w).app c ((pushout.inr f g).app c v) = b.app c v := fun v => by
    rw [← NatTrans.comp_app_apply, pushout.inr_desc]
  have hc : ∀ x, (pushout.inl f g).app c (f.app c x) = (pushout.inr f g).app c (g.app c x) :=
    fun x => by rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, pushout.condition]
  intro x y hxy
  rcases Types.eq_or_eq_of_isPushout hP x with ⟨u, rfl⟩ | ⟨v, rfl⟩ <;>
    rcases Types.eq_or_eq_of_isPushout hP y with ⟨u', rfl⟩ | ⟨v', rfl⟩
  · rw [hl, hl] at hxy
    rw [ha hxy]
  · rw [hl, hr] at hxy
    obtain ⟨x, rfl, rfl⟩ := hab _ _ hxy
    exact hc x
  · rw [hr, hl] at hxy
    obtain ⟨x, rfl, rfl⟩ := hab _ _ hxy.symm
    exact (hc x).symm
  · rw [hr, hr] at hxy
    rw [hb hxy]

/-- Pushout-products of maps injective at `c` are injective at `c`.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §26.4, unnumbered.
Catalogue: qt-con-n-quasicategory-ara. -/
theorem injective_app_pushoutProduct {K L A B : (Theta (n + 1))ᵒᵖ ⥤ Type} (e : K ⟶ L)
    (i : A ⟶ B) (c : (Theta (n + 1))ᵒᵖ) (he : Function.Injective (e.app c))
    (hi : Function.Injective (i.app c)) : Function.Injective ((pushoutProduct e i).app c) := by
  have fst : ∀ {X Y X' Y' : (Theta (n + 1))ᵒᵖ ⥤ Type} (p : X ⟶ X') (q : Y ⟶ Y') z,
      (prod.fst : X' ⨯ Y' ⟶ X').app c ((prod.map p q).app c z) =
        p.app c ((prod.fst : X ⨯ Y ⟶ X).app c z) := fun p q z => by
    rw [← NatTrans.comp_app_apply, prod.map_fst, NatTrans.comp_app_apply]
  have snd : ∀ {X Y X' Y' : (Theta (n + 1))ᵒᵖ ⥤ Type} (p : X ⟶ X') (q : Y ⟶ Y') z,
      (prod.snd : X' ⨯ Y' ⟶ Y').app c ((prod.map p q).app c z) =
        q.app c ((prod.snd : X ⨯ Y ⟶ Y).app c z) := fun p q z => by
    rw [← NatTrans.comp_app_apply, prod.map_snd, NatTrans.comp_app_apply]
  refine injective_app_pushout_desc _ c (fun z z' h => ?_) (fun z z' h => ?_) (fun u v h => ?_)
  · refine FunctorToTypes.prod_ext' _ _ c _ _ (he ?_) ?_
    · rw [← fst, ← fst, h]
    · have := congrArg ((prod.snd : L ⨯ B ⟶ B).app c) h
      rwa [snd, snd] at this
  · refine FunctorToTypes.prod_ext' _ _ c _ _ ?_ (hi ?_)
    · have := congrArg ((prod.fst : L ⨯ B ⟶ L).app c) h
      rwa [fst, fst] at this
    · rw [← snd, ← snd, h]
  · have h1 := congrArg ((prod.fst : L ⨯ B ⟶ L).app c) h
    have h2 := congrArg ((prod.snd : L ⨯ B ⟶ B).app c) h
    rw [fst, fst] at h1
    rw [snd, snd] at h2
    refine ⟨FunctorToTypes.prodMk ((prod.fst : K ⨯ B ⟶ K).app c u)
      ((prod.snd : L ⨯ A ⟶ A).app c v), ?_, ?_⟩
    · refine FunctorToTypes.prod_ext' _ _ c _ _ ?_ ?_
      · rw [fst, FunctorToTypes.prodMk_fst]
        rfl
      · rw [snd, FunctorToTypes.prodMk_snd]
        exact h2.symm
    · refine FunctorToTypes.prod_ext' _ _ c _ _ ?_ ?_
      · rw [fst, FunctorToTypes.prodMk_fst]
        exact h1
      · rw [snd, FunctorToTypes.prodMk_snd]
        rfl

/-- A map `θ → [1](c₀)` in `Θ_{n+1}` from a map `[m] → [1]` of bases.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §26.4, unnumbered.
Catalogue: qt-con-n-quasicategory-ara. -/
def toHorizontalOne (θ : Theta (n + 1)) (ψ : (baseFunctor n).obj θ ⟶ ⦋1⦌) :
    θ ⟶ (Theta.horizontal n).obj ⦋1⦌ :=
  Quiver.Hom.op ⟨ψ.op, fun _ _ _ => toPoint n _⟩

/-- Maps into `[1](c₀)` are determined by their base.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §26.4, unnumbered.
Catalogue: qt-con-n-quasicategory-ara. -/
theorem toHorizontalOne_ext {θ : Theta (n + 1)} (f g : θ ⟶ (Theta.horizontal n).obj ⦋1⦌)
    (h : (baseFunctor n).map f = (baseFunctor n).map g) : f = g := by
  apply Quiver.Hom.unop_inj
  exact Wreath.Hom.ext' (Quiver.Hom.unop_inj h) (fun _ _ _ _ => toPoint_ext n _ _)

/-- The map `[m] → [1]` classifying an upward-closed set of vertices.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §26.4, unnumbered.
Catalogue: qt-con-n-quasicategory-ara. -/
def stepHom {m : SimplexCategory} (p : Fin (m.len + 1) → Prop) [DecidablePred p]
    (hp : ∀ x y, x ≤ y → p x → p y) : m ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk ⟨fun x => if p x then 1 else 0, fun x y hxy => by
    dsimp only
    split_ifs with h₁ h₂
    · exact le_rfl
    · exact absurd (hp x y hxy h₁) h₂
    · exact Fin.zero_le _
    · exact le_rfl⟩

/-- Segal maps of Segal coverings are injective on vertices.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §26.4, unnumbered.
Catalogue: qt-con-n-quasicategory-ara. -/
theorem injective_app_segalMap (sq : Square (Theta (n + 1))) (hsq : IsSegalCovering sq) :
    Function.Injective ((segalMap sq).app (op (vertex n))) := by
  obtain ⟨hpo, h12, h13, h24, h34, -⟩ := hsq
  have inj : ∀ {X Y : Theta (n + 1)} (φ : X ⟶ Y), Theta.inert (n + 1) φ →
      Function.Injective ((baseFunctor n).map φ).toOrderHom := by
    rintro X Y φ ⟨⟨c, hc⟩, -⟩ x y hxy
    have := (hc x).symm.trans ((congrArg Fin.val hxy).trans (hc y))
    exact Fin.ext (by omega)
  have canc : ∀ {X Y : Theta (n + 1)} (φ : X ⟶ Y), Theta.inert (n + 1) φ →
      ∀ u u' : vertex n ⟶ X, u ≫ φ = u' ≫ φ → u = u' := fun φ hφ u u' h =>
    vertex_hom_ext _ _ (inj φ hφ (congrArg (fun v => ((baseFunctor n).map v).toOrderHom 0) h :))
  refine injective_app_pushout_desc _ _ (canc _ h24) (canc _ h34) (fun u v huv => ?_)
  change u ≫ sq.f₂₄ = v ≫ sq.f₃₄ at huv
  suffices ∃ k, ((baseFunctor n).map sq.f₁₃).toOrderHom k =
      ((baseFunctor n).map v).toOrderHom 0 by
    obtain ⟨k, hk⟩ := this
    have hv : vertexMap sq.X₁ k ≫ sq.f₁₃ = v := vertex_hom_ext _ _ hk
    refine ⟨vertexMap sq.X₁ k, canc _ h24 _ _ ?_, hv⟩
    change (vertexMap sq.X₁ k ≫ sq.f₁₂) ≫ sq.f₂₄ = u ≫ sq.f₂₄
    rw [huv, ← hv, Category.assoc, Category.assoc, sq.fac]
  obtain ⟨⟨c, hc⟩, -⟩ := h13
  by_contra hne
  push Not at hne
  set vb := ((baseFunctor n).map v).toOrderHom 0
  have key : ∀ (ψ₂ : (baseFunctor n).obj sq.X₂ ⟶ ⦋1⦌) (ψ₃ : (baseFunctor n).obj sq.X₃ ⟶ ⦋1⦌),
      (baseFunctor n).map sq.f₁₂ ≫ ψ₂ = (baseFunctor n).map sq.f₁₃ ≫ ψ₃ →
        ψ₂.toOrderHom (((baseFunctor n).map u).toOrderHom 0) = ψ₃.toOrderHom vb := by
    intro ψ₂ ψ₃ h
    have w : sq.f₁₂ ≫ toHorizontalOne _ ψ₂ = sq.f₁₃ ≫ toHorizontalOne _ ψ₃ :=
      toHorizontalOne_ext _ _ (by rw [Functor.map_comp, Functor.map_comp]; exact h)
    have e₂ := hpo.inl_desc _ _ w
    have e₃ := hpo.inr_desc _ _ w
    have h₂ : ((baseFunctor n).map (u ≫ sq.f₂₄ ≫ hpo.desc _ _ w)).toOrderHom 0 =
        ψ₂.toOrderHom (((baseFunctor n).map u).toOrderHom 0) := by rw [e₂]; rfl
    have h₃ : ((baseFunctor n).map (v ≫ sq.f₃₄ ≫ hpo.desc _ _ w)).toOrderHom 0 =
        ψ₃.toOrderHom vb := by rw [e₃]; rfl
    rw [← h₂, ← h₃, ← Category.assoc, huv, Category.assoc]
  have hc' : ∀ j, (((baseFunctor n).map sq.f₁₃).toOrderHom j : ℕ) = c + j := hc
  rcases lt_or_ge (vb : ℕ) c with hlt | hge
  · have := key (SimplexCategory.const _ ⦋1⦌ 1)
      (stepHom (fun x => vb < x) (fun x y hxy h => lt_of_lt_of_le h hxy))
      (by
        ext j
        exact congrArg Fin.val (if_pos (show vb < ((baseFunctor n).map sq.f₁₃).toOrderHom j from
          Fin.lt_def.2 (by rw [hc' j]; omega))).symm)
    exact absurd (this.trans (if_neg (lt_irrefl vb))) (by rw [SimplexCategory.const_apply]; decide)
  · have hgt : c + ((baseFunctor n).obj sq.X₁).len < vb := by
      by_contra hle
      push Not at hle
      exact hne ⟨(vb : ℕ) - c, by omega⟩ (Fin.ext (by rw [hc']; simp only; omega))
    have := key (SimplexCategory.const _ ⦋1⦌ 0)
      (stepHom (fun x => vb ≤ x) (fun x y hxy h => le_trans h hxy))
      (by
        ext j
        exact congrArg Fin.val (if_neg (show ¬ vb ≤ ((baseFunctor n).map sq.f₁₃).toOrderHom j from
          fun h => absurd (Fin.le_def.1 h) (by rw [hc' j]; omega))).symm)
    exact absurd (this.trans (if_pos le_rfl)) (by rw [SimplexCategory.const_apply]; decide)

/-- The source of a free-living invertible cell is injective on vertices.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §26.4, unnumbered.
Catalogue: qt-con-n-quasicategory-ara. -/
theorem injective_app_invertibleCellSource (k n : ℕ) (h : k ≤ n) :
    Function.Injective ((yonedaEquiv.symm (invertibleCellSource k n h)).app (op (vertex n))) := by
  intro x y hxy
  cases k with
  | zero => exact vertex_hom_ext _ _ (Subsingleton.elim (α := Fin 1) _ _)
  | succ k =>
    cases n with
    | zero => exact absurd h (Nat.not_succ_le_zero k)
    | succ n =>
      have hb : 𝟙 _ ≫ (toWreathHom x).base = 𝟙 _ ≫ (toWreathHom y).base :=
        congrArg (SuspensionCell.base (X := invertibleCell k n (Nat.le_of_succ_le_succ h))
          (T := vertex (n + 1))) hxy
      rw [Category.id_comp, Category.id_comp] at hb
      exact vertex_hom_ext _ _ (congrArg (fun b => b.unop.toOrderHom 0) hb)

/-- Every generator of the `J`-anodyne extensions is injective on vertices.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §26.4, unnumbered.
Catalogue: qt-con-n-quasicategory-ara. -/
theorem injective_app_quasicategoryAnodyne (k : ℕ) {A B : (Theta (n + 1))ᵒᵖ ⥤ Type}
    (j : A ⟶ B) (hj : quasicategoryAnodyne n k j) : Function.Injective (j.app (op (vertex n))) := by
  induction k generalizing A B with
  | zero =>
    rcases hj with (⟨⟨sq, hsq⟩⟩ | ⟨⟨k, hk⟩⟩) | ⟨⟨ε, A, B, i, hi⟩⟩
    · exact injective_app_segalMap sq hsq
    · exact injective_app_invertibleCellSource k n hk
    · refine injective_app_pushoutProduct _ _ _ (fun x y _ => ComposableArrows.ext₀ ?_)
        ((mono_iff_injective _).1 inferInstance)
      exact Subsingleton.elim (α := Discrete PUnit) _ _
  | succ k ih =>
    obtain ⟨⟨A, B, i, hi⟩⟩ := hj
    refine injective_app_pushoutProduct _ _ _ (fun x y h => ComposableArrows.ext₀ ?_) (ih i hi)
    exact Discrete.ext (congrArg (fun s => (s.obj 0).as) h :)

variable (n) in
/-- Ara's interval `J` is an `(n + 1)`-quasicategory: it extends along every map injective on
vertices, and every generator is one.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §26.4, unnumbered.
Catalogue: qt-con-n-quasicategory-ara. -/
theorem isQuasicategory_interval : IsQuasicategory n (interval n (Codiscrete Bool)) :=
  fun k _ _ j hj f => interval_extend j (injective_app_quasicategoryAnodyne k j hj) f

/-- Maps to a representable `Θ_{n+1}`-set extend along every generator in exactly one way. -/
theorem isLocal_quasicategoryAnodyne_yoneda (U : Theta (n + 1)) (k : ℕ)
    {A B : (Theta (n + 1))ᵒᵖ ⥤ Type} (j : A ⟶ B) (hj : quasicategoryAnodyne n k j) :
    (ObjectProperty.singleton (yoneda.obj U)).isLocal j := by
  induction k generalizing A B with
  | zero =>
    rcases hj with (⟨⟨sq, hsq⟩⟩ | ⟨⟨k, hk⟩⟩) | ⟨⟨ε, A, B, i, hi⟩⟩
    · exact isLocal_segalMap_yoneda hsq U
    · exact isLocal_invertibleCellSource k n hk U
    · exact (ignoresIsos_yoneda U).isLocal_endPoint ε i
  | succ k ih =>
    obtain ⟨⟨A, B, i, hi⟩⟩ := hj
    exact (ignoresIsos_yoneda U).isLocal_boundary (ih i hi)

/-- Every representable `Θ_{n+1}`-set, so every cell and every pasting of cells, is an
`(n + 1)`-quasicategory. -/
theorem isQuasicategory_yoneda (U : Theta (n + 1)) : IsQuasicategory n (yoneda.obj U) :=
  fun k _ _ j hj f => (isLocal_quasicategoryAnodyne_yoneda U k j hj _ ⟨()⟩).2 f

/-- The suspension of the `Θ_n`-set represented by `T` is represented by the suspension of `T`. -/
def suspensionYonedaIso (T : Theta n) :
    suspension (yoneda.obj T) ≅ yoneda.obj ((Theta.suspend n).obj T) :=
  NatIso.ofComponents (fun S => Equiv.toIso
    { toFun x := Quiver.Hom.op ⟨x.base, fun i j h => (x.fiber i j h).unop⟩
      invFun f := ⟨(toWreathHom f).base, fun i j h => ((toWreathHom f).fiber i j h).op⟩
      left_inv _ := rfl
      right_inv _ := rfl })

/-- An `(n + 1)`-quasicategory extends along `∂J × B ∪ J × A → J × B` for every generator
`A → B`. -/
theorem IsQuasicategory.extend_boundary {X : (Theta (n + 1))ᵒᵖ ⥤ Type} (hX : IsQuasicategory n X)
    {A B : (Theta (n + 1))ᵒᵖ ⥤ Type} {i : A ⟶ B} {k : ℕ} (hi : quasicategoryAnodyne n k i)
    (u : interval n (Discrete Bool) ⨯ B ⟶ X) (v : interval n (Codiscrete Bool) ⨯ A ⟶ X)
    (w : Limits.prod.map (𝟙 _) i ≫ u = Limits.prod.map (intervalMap n id) (𝟙 A) ≫ v) :
    ∃ g : interval n (Codiscrete Bool) ⨯ B ⟶ X,
      Limits.prod.map (intervalMap n id) (𝟙 B) ≫ g = u ∧ Limits.prod.map (𝟙 _) i ≫ g = v := by
  obtain ⟨g, hg⟩ := hX (k + 1) _ (MorphismProperty.ofHoms.mk (⟨A, B, i, hi⟩ :
    Σ (A B : (Theta (n + 1))ᵒᵖ ⥤ Type), {i : A ⟶ B // quasicategoryAnodyne n k i}))
    (pushout.desc u v w)
  refine ⟨g, ?_, ?_⟩
  · rw [← pushout.inl_desc u v w, ← hg, pushoutProduct, pushout.inl_desc_assoc]
  · rw [← pushout.inr_desc u v w, ← hg, pushoutProduct, pushout.inr_desc_assoc]

/-- A map of `Θ_n`-sets gives a map of their suspensions. -/
def suspensionMap {X Y : (Theta n)ᵒᵖ ⥤ Type} (f : X ⟶ Y) : suspension X ⟶ suspension Y where
  app T := TypeCat.ofHom fun x => ⟨x.base, fun i j h => f.app _ (x.fiber i j h)⟩
  naturality S T φ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    refine SuspensionCell.ext' (X := Y) (T := T.unop) rfl fun i j h h' => ?_
    exact NatTrans.naturality_apply f _ _

variable (n) in
/-- The map `J → J` to the first end point. -/
def intervalCollapse : interval n (Codiscrete Bool) ⟶ interval n (Codiscrete Bool) :=
  Functor.whiskerLeft _ (nerveMap ((Functor.const _).obj ⟨false⟩))

variable (n) in
/-- The suspended interval `ΣJ`: two parallel `1`-cells and an invertible `2`-cell between them. -/
abbrev suspendedInterval : (Theta (n + 2))ᵒᵖ ⥤ Type :=
  suspension (interval n (Codiscrete Bool))

variable (n) in
/-- The first `1`-cell of the suspended interval. -/
def suspendedSource : yoneda.obj (cell (n + 2) 1 (Nat.le_add_left 1 (n + 1))) ⟶
    suspendedInterval n :=
  yonedaEquiv.symm (invertibleCellSource 1 (n + 1) (Nat.le_add_left 1 n))

theorem suspendedSource_collapse :
    suspendedSource n ≫ suspensionMap (intervalCollapse n) = suspendedSource n := by
  apply yonedaEquiv.injective
  rw [yonedaEquiv_comp]
  refine (congrArg _ (Equiv.apply_symm_apply _ _)).trans
    (Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm)
  refine SuspensionCell.ext' (X := interval n (Codiscrete Bool)) rfl fun _ _ _ _ => ?_
  exact ComposableArrows.ext₀ rfl

/-- The two `1`-cells of the suspended interval differ. -/
theorem suspensionMap_intervalCollapse_ne_id : suspensionMap (intervalCollapse n) ≠ 𝟙 _ := by
  intro h
  let x : SuspensionCell (interval n (Codiscrete Bool)) ((Theta.horizontal (n + 1)).obj ⦋1⦌) :=
    ⟨𝟙 _, fun _ _ _ => ComposableArrows.mk₀ (⟨true⟩ : Codiscrete Bool)⟩
  let i : (SimplexCategory.intervalModBoundary.obj (op ⦋1⦌)).obj.Nonbase :=
    ⟨some ⟨𝟙 _, Function.surjective_id⟩, Option.some_ne_none _⟩
  have hi : (SimplexCategory.intervalModBoundary.map (𝟙 (op ⦋1⦌))).hom.toFun i.1 = i.1 := by
    rw [Functor.map_id]
    rfl
  have hx : (suspensionMap (intervalCollapse n)).app (op ((Theta.horizontal (n + 1)).obj ⦋1⦌)) x =
      x := by
    rw [h]
    rfl
  have hf : ∀ {z z' : SuspensionCell (interval n (Codiscrete Bool))
      ((Theta.horizontal (n + 1)).obj ⦋1⦌)} (h h'), z = z' → z.fiber i i h = z'.fiber i i h' := by
    rintro z _ h h' rfl
    rfl
  have e := congrArg (fun c : ComposableArrows (Codiscrete Bool) 0 => c.obj 0)
    (hf (z := (suspensionMap (intervalCollapse n)).app _ x) (z' := x) hi hi hx)
  exact Bool.noConfusion (show false = true from congrArg Codiscrete.as e)

/-- The suspended interval is no quasicategory of dimension two or more: an invertible `2`-cell
joins its two parallel `1`-cells, but `J` does not identify them. -/
theorem not_isQuasicategory_suspendedInterval :
    ¬ IsQuasicategory (n + 1) (suspendedInterval n) := by
  intro h
  let m : Bool → (suspendedInterval n ⟶ suspendedInterval n) := fun b =>
    cond b (𝟙 _) (suspensionMap (intervalCollapse n))
  have hm (b : Bool) : suspendedSource n ≫ m b = suspendedSource n := by
    cases b
    exacts [suspendedSource_collapse, Category.comp_id _]
  have hs (b : Bool) : prod.lift (toBoundary b _) (𝟙 _) ≫ Limits.prod.map (𝟙 _)
      (suspendedSource n) = suspendedSource n ≫ prod.lift (toBoundary b _) (𝟙 _) := by
    rw [prod.lift_map, prod.comp_lift, Category.comp_id, Category.comp_id, Category.id_comp]
    rfl
  obtain ⟨g, hg, -⟩ := h.extend_boundary (i := suspendedSource n) (k := 0)
    (Or.inl (Or.inr (MorphismProperty.ofHoms.mk
      (⟨1, Nat.le_add_left 1 n⟩ : {k : ℕ // k ≤ n + 1}))))
    (boundaryDesc m) (prod.snd ≫ suspendedSource n) (boundary_hom_ext fun b => by
      rw [← Category.assoc, hs, Category.assoc, lift_boundaryDesc, hm, prod.map_snd_assoc,
        Category.id_comp, prod.lift_snd_assoc, Category.id_comp])
  have hend (b : Bool) : prod.lift (toBoundary b _ ≫ intervalMap (n + 1) id) (𝟙 _) ≫ g = m b := by
    rw [← lift_boundaryDesc m b, ← hg, prod.lift_map_assoc, Category.comp_id]
  refine suspensionMap_intervalCollapse_ne_id ((hend false).symm.trans (Eq.trans ?_ (hend true)))
  ext T x
  exact (congrArg (g.app T) (lift_app_apply _ _ T x)).trans
    ((ignoresIsos_suspension _ g T _ _ _).trans (congrArg (g.app T) (lift_app_apply _ _ T x)).symm)

end Theta

end CategoryTheory

/-- In an `n`-complicial set every `(n + 1)`-simplex is thin.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §26.4, unnumbered.
Catalogue: qt-con-weak-complicial-set. -/
theorem SSet.Stratified.IsNComplicial.thin_of_dim {n : ℕ} {X : SSet.Stratified.{u}}
    (h : X.IsNComplicial n) (x : X.toSSet _⦋n + 1⦌) : x ∈ X.thin n := by
  rw [h.2.2 n le_rfl]
  exact Set.mem_univ x

/-- The maximally marked point is `n`-complicial for every `n`.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §26.4, unnumbered.
Catalogue: qt-con-weak-complicial-set. -/
theorem SSet.Stratified.maximal_point_isNComplicial (n : ℕ) :
    (SSet.Stratified.maximal Δ[0]).IsNComplicial n :=
  ⟨fun _ _ _ _ _ => ⟨⟨SSet.stdSimplex.isTerminalObj₀.from _, fun _ _ _ => Set.mem_univ _⟩,
    SSet.Stratified.Hom.ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)⟩,
    fun _ _ _ _ _ => ⟨⟨SSet.stdSimplex.isTerminalObj₀.from _, fun _ _ _ => Set.mem_univ _⟩,
    SSet.Stratified.Hom.ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)⟩, fun _ _ => rfl⟩

/-- `Δ[1]` with the minimal marking is not `0`-complicial: its non-degenerate edge is not thin,
while `0`-triviality makes every edge thin.
See more: Schommer-Pries, Dualizability in low-dimensional higher category theory, §26.4, unnumbered.
Catalogue: qt-con-weak-complicial-set. -/
theorem SSet.Stratified.not_minimal_stdSimplex_one_isNComplicial_zero :
    ¬ (SSet.Stratified.minimal (Δ[1] : SSet.{u})).IsNComplicial 0 := fun h =>
  SSet.stdSimplex.objEquiv_symm_id_mem_nonDegenerate.{u} 1
    (show _ ∈ (SSet.Stratified.minimal (Δ[1] : SSet.{u})).thin 0 from
      (h.2.2 0 le_rfl).symm ▸ Set.mem_univ _)

/-- The nerve of a partial order is `1`-complicial when the identities and all simplices of
dimension above one are thin. -/
theorem SSet.Stratified.isNComplicial_one_nerve {P : Type u} [PartialOrder P] :
    (ComplementaryLemmas.identityMarkedNerve P).IsNComplicial 1 :=
  ⟨ComplementaryLemmas.isComplicial_identityMarkedNerve,
    ComplementaryLemmas.isSaturated_identityMarkedNerve_iff.2 fun _ _ => le_antisymm,
    fun m hm => Set.eq_univ_of_forall fun _ h => by omega⟩

/-- The nerve of a preorder with two isomorphic objects is not `1`-complicial when only the
identities among its edges are thin, although it is complicial and `1`-trivial: the isomorphism is
not thin. -/
theorem SSet.Stratified.not_isNComplicial_one_nerve {P : Type} [Preorder P] {x y : P}
    (hxy : x ≤ y) (hyx : y ≤ x) (h : x ≠ y) :
    ¬ (ComplementaryLemmas.identityMarkedNerve P).IsNComplicial 1 := fun hP =>
  h (ComplementaryLemmas.isSaturated_identityMarkedNerve_iff.1 hP.2.1 x y hxy hyx)

namespace TangentialStructure

/-- The empty simplicially enriched category.
See more: Ayala–Francis, The cobordism hypothesis, Definition 3.4.
Catalogue: qt-def-stable-tangential-structure. -/
abbrev emptyEnriched : EnrichedCategory SSet.{0} Empty where
  Hom a := a.elim
  id a := a.elim
  comp a := a.elim
  id_comp a := a.elim
  comp_id a := a.elim
  assoc a := a.elim

/-- The empty tangential structure `∅ → Vectinj`.
See more: Ayala–Francis, The cobordism hypothesis, Definition 3.4.
Catalogue: qt-def-stable-tangential-structure. -/
noncomputable def empty : TangentialStructure where
  carrier := Empty
  enriched := emptyEnriched
  toVectInj := letI := emptyEnriched
    { obj := fun a => a.elim, map := fun a => a.elim, map_id := fun a => a.elim,
      map_comp := fun a => a.elim }

/-- The empty tangential structure is stable (vacuously).
See more: Ayala–Francis, The cobordism hypothesis, Definition 3.4.
Catalogue: qt-def-stable-tangential-structure. -/
theorem empty_isStable : empty.IsStable :=
  fun y => y.elim

/-- The `n`-framing `∗ → Vectinj` is not stable for `n ≥ 1`: `ℝ⁰ → ℝⁿ` has no lift, since a lift
would need `ℝ⁰ ≃ ℝⁿ` (Ayala–Francis, Example 3.5 states this for `n > 1`).
See more: Ayala–Francis, The cobordism hypothesis, Definition 3.4.
Catalogue: qt-def-stable-tangential-structure. -/
theorem framed_not_isStable {n : ℕ} (hn : 0 < n) : ¬ (framed n).IsStable := by
  intro h
  obtain ⟨x, f, u, -, hdim, -⟩ := h () (⟨0⟩ : VectInj)
    ((TopCat.toSSetObj₀Equiv (X := TopCat.of {g : EuclideanSpace ℝ (Fin 0) →L[ℝ]
      EuclideanSpace ℝ (Fin n) // Function.Injective g})).symm
      ⟨0, fun a b _ => (EuclideanSpace.equiv (Fin 0) ℝ).injective (funext fun i => i.elim0)⟩)
  have : n = 0 := hdim
  omega

/-- Isomorphisms of simplicial sets are weak equivalences.
See more: Ayala–Francis, The cobordism hypothesis, Definition 3.4.
Catalogue: qt-def-stable-tangential-structure. -/
theorem isWeakEquivalence_of_isIso {X Y : SSet.{0}} (f : X ⟶ Y) [IsIso f] :
    SSet.IsWeakEquivalence f := by
  intro K _
  refine ⟨fun g ↦ ⟨inv f ≫ g, ?_⟩, fun h h' hh ↦ ?_⟩
  · rw [IsIso.hom_inv_id_assoc]
    exact Relation.EqvGen.refl _
  · have key : ∀ a b : X ⟶ K,
        Relation.EqvGen (fun a b : X ⟶ K ↦ Nonempty (SSet.Homotopy a b)) a b →
        Relation.EqvGen (fun a b : Y ⟶ K ↦ Nonempty (SSet.Homotopy a b)) (inv f ≫ a)
          (inv f ≫ b) := by
      intro a b hab
      induction hab with
      | rel a b hab => exact .rel _ _ ⟨SSet.RelativeMorphism.Homotopy.precomp hab.some
          (SSet.RelativeMorphism.botEquiv.symm (inv f)) (SSet.Subcomplex.isInitialBot.hom_ext _ _)⟩
      | refl => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
    simpa only [IsIso.inv_hom_id_assoc] using key _ _ hh

/-- Maps into a simplicial set all of whose simplex sets are subsingletons agree.
See more: Ayala–Francis, The cobordism hypothesis, Definition 3.4.
Catalogue: qt-def-stable-tangential-structure. -/
theorem hom_ext_of_subsingleton {Y Z : SSet.{0}} (hZ : ∀ k, Subsingleton (Z.obj k))
    (f g : Y ⟶ Z) : f = g := by
  ext k y
  exact (hZ k).elim _ _

/-- The hom-complexes `Vectinj(ℝ⁰, ℝ⁰)` are points: every simplex set is a subsingleton.
See more: Ayala–Francis, The cobordism hypothesis, Definition 3.4.
Catalogue: qt-def-stable-tangential-structure. -/
theorem subsingleton_hom_zero (k : SimplexCategoryᵒᵖ) :
    Subsingleton ((TopCat.toSSet.obj (TopCat.of {f : EuclideanSpace ℝ (Fin 0) →L[ℝ]
      EuclideanSpace ℝ (Fin 0) // Function.Injective f})).obj k) := by
  refine ⟨fun a b => (TopCat.toSSetObjEquiv _ k).injective (ContinuousMap.ext fun x => ?_)⟩
  exact Subtype.ext (ContinuousLinearMap.ext fun v => Subsingleton.elim _ _)

open MonoidalCategory in
/-- The `0`-framing `∗ → Vectinj`, selecting `ℝ⁰`, is stable: every `v → ℝ⁰` has `v = ℝ⁰`, the
identity of `∗` is a Cartesian lift, and every hom-complex in sight is a point.
See more: Ayala–Francis, The cobordism hypothesis, Definition 3.4.
Catalogue: qt-def-stable-tangential-structure. -/
theorem framed_zero_isStable : (framed 0).IsStable := by
  rintro ⟨⟩ ⟨d⟩ e
  obtain rfl : d = 0 := by
    obtain ⟨g, hg⟩ := TopCat.toSSetObj₀Equiv e
    have h := LinearMap.finrank_le_finrank_of_injective (f := g.toLinearMap) hg
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) ≤
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 0)) at h
    rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at h
    omega
  have hp : ∀ {W : SSet.{0}} (f g : W ⟶ 𝟙_ SSet.{0}), f = g :=
    fun _ _ => CartesianMonoidalCategory.toUnit_unique _ _
  refine ⟨(), (CartesianMonoidalCategory.toUnit (Δ[0] : SSet.{0})).app _
    ((SSet.stdSimplex.objEquiv (m := op ⦋0⦌)).symm (𝟙 _)), e, fun z => ?_, rfl,
    (TopCat.toSSetObjEquiv _ _).symm (ContinuousMap.const _ (TopCat.toSSetObj₀Equiv e)),
    (subsingleton_hom_zero _).elim _ _, (subsingleton_hom_zero _).elim _ _⟩
  refine @isWeakEquivalence_of_isIso _ _ _ ⟨⟨CartesianMonoidalCategory.toUnit _, hp _ _, ?_⟩⟩
  refine pullback.hom_ext (CartesianMonoidalCategory.hom_ext _ _ (hp _ _)
    (hom_ext_of_subsingleton subsingleton_hom_zero _ _))
    (MonoidalClosed.uncurry_injective (hom_ext_of_subsingleton subsingleton_hom_zero _ _))

end TangentialStructure

end
