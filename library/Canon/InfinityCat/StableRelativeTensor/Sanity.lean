/-
Tests of relative tensor products of presentable stable infinity-categories.
-/
import Canon.AlgebraicTopology.Quasicategory.Presentable.Foundations.Sanity
import Canon.InfinityCat.EnvelopingAlgebra.Sanity
import Canon.InfinityCat.LeftTensored.Sanity
import Canon.InfinityCat.PresentableCategory.Sanity
import Canon.InfinityCat.StableRelativeTensor
import Canon.InfinityCat.StableTensorProduct.Sanity
import Canon.Lemmas.FurtherTheory.RelativeTensor.BarEnds
import Canon.Lemmas.FurtherTheory.RelativeTensor.OneObjectBase
import Canon.Lemmas.FurtherTheory.RelativeTensor.StableComparison
import Canon.Lemmas.FurtherTheory.StableRelativeTensor.OrderedBarEnds
import Canon.Lemmas.InfinityCat.CocontinuousFunctors
import Canon.Lemmas.InfinityCat.InitialValuedFunctors
import Canon.Lemmas.InfinityCat.LocalizationNerve
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.MeetFamiliesCut
import Canon.Lemmas.InfinityCat.NerveMapping
import Canon.Lemmas.InfinityCat.NerveQCat
import Canon.Lemmas.InfinityCat.RelativeTensor.Restriction
import Canon.Lemmas.InfinityCat.RelativeTensor.Uniqueness
import Canon.Lemmas.InfinityCat.StronglyInitialEquivalence
import Canon.Lemmas.InfinityCat.ZeroStableCategory
import Canon.Models.FurtherTheory.StableRelativeTensor.Sheaves

/-!
# Tests of relative tensor products of presentable stable infinity-categories

With the trivial actions of the point on the truth values, conjunction is balanced and preserves
colimits in each variable, and the first projection preserves them in the first variable only.
A functor that folds two cells to one on the bar construction over nonzero intervals does not
invert a coCartesian edge.  Conjunction exhibits no relative tensor product, as truth values are
not stable, and a functor that does exhibit one has a factorisation of every balanced functor.
The zero category is the tensor product of two copies of itself over the point, and a functor
with a zero object as its only value exhibits a tensor product only in a category all of whose
objects are initial.

With the extended natural numbers under multiplication acting on themselves from both sides,
multiplication is balanced and preserves colimits in each variable at every level of the bar
construction, and `(x, y) ↦ sign x * y` is not balanced.  In that setting balanced functors are
the functors with the two properties of the source's lemma.

For cocontinuous actions the tensor product is the one of the source, and it agrees with the tensor
product among all infinity-categories with small colimits.  Over the point it is the tensor product
of presentable stable infinity-categories.  Sheaves on `X` are the tensor product of sheaves on `X`
and on `Y` over sheaves on `Y`, for a map `X ⟶ Y` of affine stacks.
-/

namespace InfinityCat.StableRelativeTensorSanity

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

/-- The two values of an edge in the nerve of a preorder are in order. -/
theorem le_of_edge {P : Type u} [Preorder P] (s : (nerve P) _⦋1⦌) :
    nerveEquiv ((nerve P).δ 1 s) ≤ nerveEquiv ((nerve P).δ 0 s) :=
  leOfHom (nerve.homEquiv (Edge.mk' s))

/-- An edge of the nerve of a preorder that goes back is invertible. -/
theorem isInvertibleEdge_of_le {P : Type u} [Preorder P] (s : (nerve P) _⦋1⦌)
    (h : nerveEquiv ((nerve P).δ 0 s) ≤ nerveEquiv ((nerve P).δ 1 s)) :
    IsInvertibleEdge (Edge.mk' s) := by
  obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective s
  have : IsIso f := ⟨⟨homOfLE (show y ≤ x from h), Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  exact isInvertibleEdge_of_edge_eq (f := nerve.edgeMk f) rfl (isInvertibleEdge_edgeMk_of_isIso f)

/-- Over the trivial actions of the point, a coCartesian edge of the bar construction of two
nerves of preorders goes back in both components. -/
theorem le_of_isCoCartesianEdge {P : Type} [Preorder P]
    (e : (pullback (snd (nerve P) (NDelta.{0} 1)) (snd (nerve P) (NDelta.{0} 1))) _⦋1⦌)
    (he : IsCoCartesianEdge
      (barToBase (𝟙 (NDelta.{0} 1)) (snd (nerve P) _) (snd (nerve P) _)) e) :
    let a := (pullback.fst (snd (nerve P) (NDelta.{0} 1)) (snd (nerve P) _) ≫ fst _ _).app _ e
    let b := (pullback.snd (snd (nerve P) (NDelta.{0} 1)) (snd (nerve P) _) ≫ fst _ _).app _ e
    nerveEquiv ((nerve P).δ 0 a) ≤ nerveEquiv ((nerve P).δ 1 a) ∧
      nerveEquiv ((nerve P).δ 0 b) ≤ nerveEquiv ((nerve P).δ 1 b) := by
  have sq := IsPullback.of_hasPullback (snd (nerve P) (NDelta.{0} 1))
    (snd (nerve P) (NDelta.{0} 1))
  intro a b
  let β := (barToBase (𝟙 (NDelta.{0} 1)) (snd (nerve P) _) (snd (nerve P) _)).app _ e
  have hw : β = (snd (nerve P) (NDelta.{0} 1)).app _
      ((pullback.snd (snd (nerve P) (NDelta.{0} 1)) (snd (nerve P) _)).app _ e) :=
    congrArg (fun φ => φ.app _ e) sq.w
  obtain ⟨h, hh₁, hh₂⟩ := exists_app_of_isPullback sq (Δ := op ⦋1⦌)
    ((nerve P).σ 0 ((nerve P).δ 1 a), β) ((nerve P).σ 0 ((nerve P).δ 1 b), β) rfl
  have hs : (pullback (snd (nerve P) (NDelta.{0} 1)) (snd (nerve P) _)).δ 1 h =
      (pullback (snd (nerve P) (NDelta.{0} 1)) (snd (nerve P) _)).δ 1 e := by
    refine app_ext_of_isPullback sq ?_ ?_
    · rw [δ_naturality_apply, hh₁, δ_naturality_apply]
      exact Prod.ext (δ_comp_σ_succ_apply 0 ((nerve P).δ 1 a) :) rfl
    · rw [δ_naturality_apply, hh₂, δ_naturality_apply]
      exact Prod.ext (δ_comp_σ_succ_apply 0 ((nerve P).δ 1 b) :) (congrArg ((NDelta.{0} 1).δ 1) hw)
  have hb : (barToBase (𝟙 (NDelta.{0} 1)) (snd (nerve P) _) (snd (nerve P) _)).app _ h = β :=
    (congrArg (fun z => (snd (nerve P) (NDelta.{0} 1)).app _ z) hh₁).trans rfl
  obtain ⟨σ, hσ₂, hσ₁, -⟩ := he.exists_two_simplex h hs ((NDelta.{0} 1).σ 1 β)
    (δ_comp_σ_succ_apply 1 β) ((δ_comp_σ_self_apply 1 β).trans hb.symm)
  have key : ∀ F : pullback (snd (nerve P) (NDelta.{0} 1)) (snd (nerve P) _) ⟶ nerve P,
      F.app _ h = (nerve P).σ 0 ((nerve P).δ 1 (F.app _ e)) →
        nerveEquiv ((nerve P).δ 0 (F.app _ e)) ≤ nerveEquiv ((nerve P).δ 1 (F.app _ e)) := by
    intro F hF
    have h0 := le_of_edge ((nerve P).δ 0 (F.app _ σ))
    have h1 : (nerve P).δ 1 ((nerve P).δ 0 (F.app _ σ)) = (nerve P).δ 0 (F.app _ e) := by
      refine (δ_comp_δ_apply (S := nerve P) (i := (0 : Fin 2)) (j := (1 : Fin 2))
        (Fin.zero_le _) (F.app _ σ)).symm.trans ?_
      exact congrArg ((nerve P).δ 0)
        ((δ_naturality_apply F 2 σ).symm.trans (congrArg (F.app _) hσ₂))
    have h2 : (nerve P).δ 0 ((nerve P).δ 0 (F.app _ σ)) = (nerve P).δ 1 (F.app _ e) := by
      refine (δ_comp_δ_apply (S := nerve P) (i := (0 : Fin 2)) (j := (0 : Fin 2)) le_rfl
        (F.app _ σ)).symm.trans ?_
      refine (congrArg ((nerve P).δ 0) ((δ_naturality_apply F 1 σ).symm.trans
        ((congrArg (F.app _) hσ₁).trans hF))).trans ?_
      exact δ_comp_σ_self_apply 0 _
    rwa [h1, h2] at h0
  exact ⟨key _ (congrArg Prod.fst hh₁), key _ (congrArg Prod.fst hh₂)⟩

/-- The isomorphism of the fibre over `[0]` of a trivial action of the point with the acted-on
preorder. -/
theorem exists_underlyingIso (P : Type) [Preorder P] :
    ∃ e : (tensoredUnderlying (𝟙 (NDelta.{0} 1)) (snd (nerve P) (NDelta.{0} 1)) : SSet.{0}) ≅
      nerve P,
    e.hom = (tensoredUnderlying (𝟙 (NDelta.{0} 1)) (snd (nerve P) _)).ι ≫ fst _ _ := by
  let U := tensoredUnderlying (𝟙 (NDelta.{0} 1)) (snd (nerve P) (NDelta.{0} 1))
  let j : nerve P ⟶ nerve P ⊗ NDelta.{0} 1 :=
    lift (𝟙 _) (SSet.const (NDelta.pt fun _ => ⦋0⦌))
  have hj : Subcomplex.range j ≤ U := range_le_fibre _ _ _ (by rw [Category.comp_id, lift_snd])
  have hU : U.ι ≫ snd (nerve P) (NDelta.{0} 1) = SSet.const (NDelta.pt fun _ => ⦋0⦌) := by
    have := fibre_ι_comp (snd (nerve P) (NDelta.{0} 1) ≫ 𝟙 _) (NDelta.pt fun _ => ⦋0⦌)
    rwa [Category.comp_id] at this
  refine ⟨⟨U.ι ≫ fst _ _, Subcomplex.lift j hj, ?_, ?_⟩, rfl⟩
  · rw [← cancel_mono U.ι, Category.id_comp, Category.assoc, Subcomplex.lift_ι]
    ext1 <;> simp [j, hU]
  · rw [Subcomplex.lift_ι_assoc, lift_fst]

/-- The fibre of the bar construction over `[0]` sees only the two underlying objects. -/
theorem barEnds_comp (P : Type) [Preorder P] (H : nerve P ⊗ nerve P ⟶ nerve P) :
    (fibre (barToBase (𝟙 (NDelta.{0} 1)) (snd (nerve P) _) (snd (nerve P) _))
        (NDelta.pt fun _ => ⦋0⦌)).ι ≫
        lift (pullback.fst _ _ ≫ fst _ _) (pullback.snd _ _ ≫ fst _ _) ≫ H =
      barEnds (𝟙 (NDelta.{0} 1)) (snd (nerve P) _) (snd (nerve P) _) ≫
        ((tensoredUnderlying (𝟙 (NDelta.{0} 1)) (snd (nerve P) _)).ι ≫ fst _ _ ⊗ₘ
          (tensoredUnderlying (𝟙 (NDelta.{0} 1)) (snd (nerve P) _)).ι ≫ fst _ _) ≫ H := by
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  congr 1

/-- **Conjunction is balanced.**  With the trivial actions of the point on the truth values,
which are presentable, conjunction inverts the coCartesian edges and preserves colimits in each
variable, and it exhibits no relative tensor product. -/
theorem inf_balanced_not_tensor :
    let r := snd (nerve Prop) (NDelta.{0} 1)
    let G : pullback r r ⟶ nerve Prop :=
      lift (pullback.fst r r ≫ fst _ _) (pullback.snd r r ≫ fst _ _) ≫ MeetFam.infMap Prop
    (∃ _ : Quasicategory (nerve Prop), IsPresentable.{1} (nerve Prop)) ∧
      IsBalancedCocontinuous.{1} (𝟙 _) r r G ∧ ¬ IsStableRelativeTensor.{1} (𝟙 _) r r G := by
  refine ⟨⟨inferInstance,
    PresentableCategorySanity.isPresentable_succ_nerve_of_completeLattice Prop⟩, ⟨?_, ?_⟩, ?_⟩
  · intro e he
    obtain ⟨h₁, h₂⟩ := le_of_isCoCartesianEdge e he
    refine isInvertibleEdge_of_le _ ?_
    simp only [← δ_naturality_apply, NatTrans.comp_app, comp_apply]
    rw [MeetFam.nerveEquiv_infMap_app, MeetFam.nerveEquiv_infMap_app]
    simp only [δ_naturality_apply] at h₁ h₂ ⊢
    exact inf_le_inf h₁ h₂
  · refine ⟨_, ?_, by rw [barEnds_comp]; exact areNaturallyEquivalent_refl _⟩
    obtain ⟨i, hi⟩ := exists_underlyingIso Prop
    rw [← hi]
    have hiso : ∀ {X Y : SSet.{0}} (F : X ≅ Y), SSet.PreservesSmallColimits.{1} F.hom :=
      fun F K _ p c hc => SSet.mapsToColimit_of_isIso F.hom hc
    have hval : ∀ q : (nerve Prop ⊗ nerve Prop) _⦋0⦌, ∀ b x : Prop,
        nerveEquiv q.1 = b → nerveEquiv q.2 = x →
          nerveEquiv ((MeetFam.infMap Prop).app (op ⦋0⦌) q) = (b ∧ x) := fun q b x h₁ h₂ => by
      rw [MeetFam.nerveEquiv_infMap_app, h₁, h₂]
      rfl
    have hc : ∀ b : Prop,
        SSet.PreservesSmallColimits.{1}
            (lift (SSet.const (nerveEquiv.symm b)) (𝟙 (nerve Prop)) ≫ MeetFam.infMap Prop) ∧
          SSet.PreservesSmallColimits.{1}
            (lift (𝟙 (nerve Prop)) (SSet.const (nerveEquiv.symm b)) ≫ MeetFam.infMap Prop) := by
      intro b
      have hb : ∀ x : Prop, nerveEquiv ((SSet.const (nerveEquiv.symm b) :
          nerve Prop ⟶ nerve Prop).app (op ⦋0⦌) (nerveEquiv.symm x)) = b := fun x =>
        (congrArg nerveEquiv (const_app_vertex (K := nerve Prop) (X := nerve Prop) _ _)).trans
          (Equiv.apply_symm_apply _ _)
      constructor
      · rw [SSet.FoundationsSanity.preservesSmallColimits_nerve_iff]
        have hv : ∀ x : Prop, nerveEquiv ((lift (SSet.const (nerveEquiv.symm b)) (𝟙 (nerve Prop)) ≫
            MeetFam.infMap Prop).app (op ⦋0⦌) (nerveEquiv.symm x)) = (b ∧ x) := fun x =>
          hval _ b x (hb x) (Equiv.apply_symm_apply _ _)
        intro s a _ ha
        simp only [hv]
        refine ⟨?_, fun c hc h => ha.2 (fun x hx hx' hb' => hc ⟨x, hx, rfl⟩ ⟨hb', hx'⟩) h.2 h.1⟩
        rintro _ ⟨x, hx, rfl⟩
        exact fun h => ⟨h.1, ha.1 hx h.2⟩
      · rw [SSet.FoundationsSanity.preservesSmallColimits_nerve_iff]
        have hv : ∀ x : Prop, nerveEquiv ((lift (𝟙 (nerve Prop)) (SSet.const (nerveEquiv.symm b)) ≫
            MeetFam.infMap Prop).app (op ⦋0⦌) (nerveEquiv.symm x)) = (x ∧ b) := fun x =>
          hval _ x b (Equiv.apply_symm_apply _ _) (hb x)
        intro s a _ ha
        simp only [hv]
        refine ⟨?_, fun c hc h => ha.2 (fun x hx hx' hb' => hc ⟨x, hx, rfl⟩ ⟨hx', hb'⟩) h.1 h.2⟩
        rintro _ ⟨x, hx, rfl⟩
        exact fun h => ⟨ha.1 hx h.1, h.2⟩
    refine ⟨fun y => ?_, fun x => ?_⟩
    · have := SSet.FoundationsSanity.PreservesSmallColimits.comp (hiso i)
        (hc (nerveEquiv (i.hom.app _ y))).2
      erw [Equiv.symm_apply_apply, comp_lift_assoc] at this
      rw [← hi] at *
      convert this using 1
      erw [lift_map_assoc]
      simp
    · have := SSet.FoundationsSanity.PreservesSmallColimits.comp (hiso i)
        (hc (nerveEquiv (i.hom.app _ x))).1
      erw [Equiv.symm_apply_apply, comp_lift_assoc] at this
      rw [← hi] at *
      convert this using 1
      erw [lift_map_assoc]
      simp
  · rintro ⟨-, ⟨-, ⟨z, hi, ht⟩, -⟩, -⟩
    obtain ⟨q, rfl⟩ := nerveEquiv.symm.surjective z
    have h₁ := (SSet.NerveLimit.isHomTerminal_nerve_iff q).1 ht True
    have h₂ := (SSet.trivialFibrations_toUnit_homSpace_nerve_iff q False).1
      (hi (nerveEquiv.symm False))
    exact h₂ (h₁ trivial)

/-- Maps of simplicial sets carry invertible edges to invertible edges. -/
theorem isInvertibleEdge_map {X Y : SSet.{u}} (f : X ⟶ Y) {x y : X _⦋0⦌} {e : Edge x y}
    (h : IsInvertibleEdge e) : IsInvertibleEdge (Edge.mk' (f.app _ e.edge)) := by
  obtain ⟨g, l, ⟨hg⟩, ⟨hl⟩⟩ := h
  refine isInvertibleEdge_of_edge_eq (f := e.map f) rfl ⟨g.map f, l.map f, ⟨?_⟩, ⟨?_⟩⟩
  · exact Edge.map_id x f ▸ hg.map f
  · exact Edge.map_id y f ▸ hl.map f

/-- Naturally equivalent maps to the nerve of a partial order agree on vertices. -/
theorem app_eq_of_areNaturallyEquivalent {K : SSet.{0}} {F G : K ⟶ nerve Prop}
    (h : AreNaturallyEquivalent F G) (k : K _⦋0⦌) :
    nerveEquiv (F.app _ k) = nerveEquiv (G.app _ k) := by
  obtain ⟨η, h₀, h₁, hinv⟩ := h
  obtain ⟨g, -⟩ := hinv k
  have e₁ := le_of_edge (yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ η))
  have e₂ := le_of_edge g.edge
  rw [g.src_eq, g.tgt_eq] at e₂
  rw [δ_one_component, δ_zero_component, h₀, h₁] at e₁ e₂
  exact propext ⟨e₁, e₂⟩

/-- **The first projection is not balanced.**  It inverts the coCartesian edges and preserves
colimits in the first variable, and not in the second. -/
theorem fst_not_balanced :
    let p := 𝟙 (NDelta.{0} 1)
    let r := snd (nerve Prop) (NDelta.{0} 1)
    let U : SSet.{0} := tensoredUnderlying p r
    let G : pullback r r ⟶ nerve Prop := pullback.fst r r ≫ fst _ _
    (∀ e, IsCoCartesianEdge (barToBase p r r) e → IsInvertibleEdge (Edge.mk' (G.app _ e))) ∧
    (∃ H : U ⊗ U ⟶ nerve Prop,
      (∀ y, SSet.PreservesSmallColimits.{w} (lift (𝟙 U) (SSet.const y) ≫ H)) ∧
        AreNaturallyEquivalent ((fibre (barToBase p r r) (NDelta.pt fun _ => ⦋0⦌)).ι ≫ G)
          (barEnds p r r ≫ H)) ∧
    ¬ IsBalancedCocontinuous.{w} p r r G ∧
    homVertexEquiv _ _ G ∉ (balancedFunctors.{w} p r r (nerve Prop)).obj (op ⦋0⦌) := by
  obtain ⟨i, hi⟩ := exists_underlyingIso Prop
  have hnot : ¬ IsBalancedCocontinuous.{w} (𝟙 (NDelta.{0} 1)) (snd (nerve Prop) _)
      (snd (nerve Prop) _) (pullback.fst _ _ ≫ fst _ _) := by
    rintro ⟨-, H, hH, hG⟩
    let x := i.inv.app (op ⦋0⦌) (nerveEquiv.symm True)
    have hx : i.hom.app _ x = nerveEquiv.symm True :=
      congrArg (fun φ => φ.app (op ⦋0⦌) (nerveEquiv.symm True)) i.inv_hom_id
    have hbase : ∀ z : (tensoredUnderlying (𝟙 (NDelta.{0} 1)) (snd (nerve Prop) _) : SSet.{0}) _⦋0⦌,
        (snd (nerve Prop) (NDelta.{0} 1)).app _ z.1 = NDelta.pt fun _ => ⦋0⦌ :=
      fun z => (vertex_mem_fibre_iff _ _ _).1 z.2
    have hone : ∀ y, nerveEquiv (H.app (op ⦋0⦌) (x, y)) = True := by
      intro y
      obtain ⟨b, hb₁, hb₂⟩ := exists_app_of_isPullback (IsPullback.of_hasPullback
        (snd (nerve Prop) (NDelta.{0} 1)) (snd (nerve Prop) (NDelta.{0} 1))) (Δ := op ⦋0⦌)
        x.1 y.1 ((hbase x).trans (hbase y).symm)
      have hb : b ∈ (fibre (barToBase (𝟙 (NDelta.{0} 1)) (snd (nerve Prop) _)
          (snd (nerve Prop) _)) (NDelta.pt fun _ => ⦋0⦌)).obj (op ⦋0⦌) :=
        (vertex_mem_fibre_iff _ _ _).2 ((congrArg (fun z => (snd (nerve Prop)
          (NDelta.{0} 1)).app (op ⦋0⦌) z) hb₁).trans (hbase x))
      have h := app_eq_of_areNaturallyEquivalent hG ⟨b, hb⟩
      have hends : (barEnds (𝟙 (NDelta.{0} 1)) (snd (nerve Prop) _) (snd (nerve Prop) _)).app _
          ⟨b, hb⟩ = (x, y) := Prod.ext (Subtype.ext hb₁) (Subtype.ext hb₂)
      refine (congrArg (fun z => nerveEquiv (H.app (op ⦋0⦌) z)) hends.symm).trans (h.symm.trans ?_)
      refine (congrArg (fun z => nerveEquiv ((fst (nerve Prop) (NDelta.{0} 1)).app (op ⦋0⦌) z))
        hb₁).trans ?_
      exact (congrArg nerveEquiv ((congrArg (fun φ => φ.app (op ⦋0⦌) x) hi).symm.trans hx)).trans
        (Equiv.apply_symm_apply _ _)
    have hiso : SSet.PreservesSmallColimits.{w} i.inv :=
      fun K _ p c hc => SSet.mapsToColimit_of_isIso i.inv hc
    have hp := (SSet.FoundationsSanity.preservesSmallColimits_nerve_iff _).1
      (SSet.FoundationsSanity.PreservesSmallColimits.comp hiso (hH.2 x))
      (∅ : Set Prop) False inferInstance ⟨fun z hz => hz.elim, fun z _ => False.elim⟩
    have hval := hone (i.inv.app (op ⦋0⦌) (nerveEquiv.symm False))
    refine hp.2 (show False ∈ upperBounds _ by simp [upperBounds]) ?_
    refine (congrArg (fun z => nerveEquiv (H.app (op ⦋0⦌) z))
      (Prod.ext (const_app_vertex (X := (tensoredUnderlying (𝟙 (NDelta.{0} 1))
        (snd (nerve Prop) (NDelta.{0} 1)) : SSet.{0})) x _) rfl :
        (lift (SSet.const x) (𝟙 _)).app (op ⦋0⦌) (i.inv.app (op ⦋0⦌) (nerveEquiv.symm False)) =
          (x, i.inv.app (op ⦋0⦌) (nerveEquiv.symm False)))).trans hval ▸ trivial
  refine ⟨fun e he => isInvertibleEdge_of_le _ (le_of_isCoCartesianEdge e he).1,
    ⟨fst _ _ ≫ (tensoredUnderlying (𝟙 (NDelta.{0} 1)) (snd (nerve Prop) _)).ι ≫ fst _ _,
      fun y => ?_, ?_⟩, hnot, fun h => hnot ?_⟩
  · rw [lift_fst_assoc, Category.id_comp, ← hi]
    exact fun K _ p c hc => SSet.mapsToColimit_of_isIso i.hom hc
  · simp only [barEnds]
    exact areNaturallyEquivalent_refl _
  · have := (vertex_mem_fullSubcomplex_iff _).1 h
    rwa [Set.mem_ofPred_eq, Equiv.symm_apply_apply] at this

/-- **Colimit preservation does not give balancing.**  Take the base for the right module and its
part over the nonzero intervals for the left one: the fibre of the bar construction over `[0]` is
empty, so every functor preserves the colimits asked for there, and the nerve of the cut functor
sends the coCartesian edge from `[2]` to `[1]` at the outer vertices to the fold of two points,
which is not invertible. -/
theorem cut_not_balanced :
    let p := 𝟙 (NDelta.{0} 1)
    let P := fullSubcomplex (NDelta.{0} 1) {x | 0 < ((nerveEquiv x).unop.shape 0).len}
    let G : pullback p P.ι ⟶ NFin.{0} := pullback.fst p P.ι ≫ NDelta.cut 1
    (∃ H : (tensoredUnderlying p p : SSet.{0}) ⊗ (tensoredUnderlying p P.ι : SSet.{0}) ⟶ NFin.{0},
      PreservesColimitsInEachVariable.{w} H ∧
        AreNaturallyEquivalent ((fibre (barToBase p p P.ι) (NDelta.pt fun _ => ⦋0⦌)).ι ≫ G)
          (barEnds p p P.ι ≫ H)) ∧
      ¬ IsBalancedCocontinuous.{w} p p P.ι G := by
  intro p P G
  have hempty : IsEmpty ((tensoredUnderlying (𝟙 (NDelta.{0} 1)) P.ι : SSet.{0}) _⦋0⦌) :=
    ⟨fun z => by
      have h1 : z.1.1 = NDelta.pt.{0} fun _ : Fin 1 => ⦋0⦌ := (vertex_mem_fibre_iff _ _ _).1 z.2
      have h2 : 0 < ((nerveEquiv z.1.1).unop.shape 0).len :=
        (vertex_mem_fullSubcomplex_iff (X := NDelta.{0} 1) _).1 z.1.2
      rw [h1] at h2
      exact lt_irrefl 0 h2⟩
  refine ⟨⟨snd _ _ ≫ (tensoredUnderlying (𝟙 (NDelta.{0} 1)) P.ι).ι ≫ P.ι ≫ NDelta.cut 1,
    ⟨fun y => hempty.elim y, fun x K _ p c _ => hempty.elim (SSet.coconeApex c)⟩, ?_⟩, ?_⟩
  · rw [barEnds]
    erw [lift_snd_assoc]
    erw [Subcomplex.lift_ι_assoc]
    erw [Category.assoc, ← pullback.condition_assoc, Category.id_comp]
    exact areNaturallyEquivalent_refl _
  · rintro ⟨hinv, -⟩
    let g : DeltaN.of.{0} (fun _ : Fin 1 => ⦋1⦌) ⟶ DeltaN.of fun _ => ⦋2⦌ :=
      fun _ => SimplexCategory.δ (1 : Fin 3)
    let e₀ : (NDelta.{0} 1) _⦋1⦌ := ComposableArrows.mk₁ g.op
    have he₀ : e₀ ∈ P.obj (op ⦋1⦌) := fun v => by
      obtain ⟨i, rfl⟩ : ∃ i : Fin 2, v = SimplexCategory.const ⦋0⦌ ⦋1⦌ i :=
        ⟨v.toOrderHom 0, SimplexCategory.eq_const_of_zero v⟩
      fin_cases i
      · exact show 0 < (⦋2⦌ : SimplexCategory).len from Nat.zero_lt_succ _
      · exact show 0 < (⦋1⦌ : SimplexCategory).len from Nat.zero_lt_succ _
    obtain ⟨e, he₁, he₂⟩ := exists_app_of_isPullback (IsPullback.of_hasPullback
      (𝟙 (NDelta.{0} 1)) P.ι) (Δ := op ⦋1⦌) e₀ (⟨e₀, he₀⟩ : (P : SSet.{0}) _⦋1⦌) rfl
    have hbar : barToBase (𝟙 (NDelta.{0} 1)) (𝟙 _) P.ι = pullback.snd _ _ ≫ P.ι := by
      rw [barToBase, Category.id_comp, pullback.condition]
    have hco : IsCoCartesianEdge (barToBase (𝟙 (NDelta.{0} 1)) (𝟙 _) P.ι) e := by
      rw [hbar]
      intro n σ₀ τ h h'
      obtain ⟨σ, hσ₁, hσ₂⟩ := isCoCartesianEdge_fullSubcomplex_ι _
        ((pullback.snd (𝟙 (NDelta.{0} 1)) P.ι).app _ e) n (σ₀ ≫ pullback.snd _ _) τ
        (by rw [Category.assoc, h]) (congrArg ((pullback.snd (𝟙 (NDelta.{0} 1)) P.ι).app _) h')
      refine ⟨σ ≫ inv (pullback.snd (𝟙 (NDelta.{0} 1)) P.ι), ?_, ?_⟩
      · rw [← cancel_mono (pullback.snd (𝟙 (NDelta.{0} 1)) P.ι), Category.assoc, Category.assoc,
          IsIso.inv_hom_id, Category.comp_id, hσ₁]
      · rw [Category.assoc, IsIso.inv_hom_id_assoc, hσ₂]
    have h1 := hinv e hco
    have h2 : (pullback.fst (𝟙 (NDelta.{0} 1)) P.ι ≫ NDelta.cut 1).app _ e =
        (nerve.edgeMk ((DeltaN.cut.{0} 1).map g.op)).edge :=
      (congrArg ((NDelta.cut 1).app _) he₁).trans (nerveMap_app_mk₁ _ _)
    obtain ⟨r, l, ⟨hr⟩, -⟩ := isInvertibleEdge_of_edge_eq
      (f := Edge.mk' ((pullback.fst (𝟙 (NDelta.{0} 1)) P.ι ≫ NDelta.cut 1).app _ e))
      (f' := nerve.edgeMk ((DeltaN.cut.{0} 1).map g.op)) h2 h1
    have h3 := nerve.homEquiv_comp hr
    rw [nerve.homEquiv_edgeMk] at h3
    erw [← nerve.edgeMk_id, nerve.homEquiv_edgeMk] at h3
    have hinj : Function.Injective ((DeltaN.cut.{0} 1).map g.op) := fun a b hab => by
      have ha := congrFun h3 a
      have hb := congrFun h3 b
      change ((DeltaN.cut.{0} 1).map g.op a).bind _ = some a at ha
      change ((DeltaN.cut.{0} 1).map g.op b).bind _ = some b at hb
      rw [hab] at ha
      exact Option.some.inj (ha.symm.trans hb)
    let cell (c : Fin 2) : Fin (DeltaN.numCells fun _ : Fin 1 => ⦋2⦌) :=
      DeltaN.cellEquiv (fun _ : Fin 1 => ⦋2⦌) fun _ => c
    have hg : DeltaN.IsActive g := fun _ => ⟨rfl, rfl⟩
    have hsub : ∀ a b : Fin (DeltaN.numCells fun _ : Fin 1 => ⦋1⦌), a = b := fun a b =>
      Fin.ext (by
        have ha := a.isLt
        have hb := b.isLt
        have : DeltaN.numCells (fun _ : Fin 1 => ⦋1⦌) = 1 := rfl
        omega)
    obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (DeltaN.cut_map_ne_none_of_isActive hg (cell 0))
    obtain ⟨d', hd'⟩ :=
      Option.ne_none_iff_exists'.1 (DeltaN.cut_map_ne_none_of_isActive hg (cell 1))
    obtain rfl := hsub d' d
    exact absurd (congrFun ((DeltaN.cellEquiv (fun _ : Fin 1 => ⦋2⦌)).injective
      (hinj (hd.trans hd'.symm))) 0) (by decide)

/-- A functor that exhibits a relative tensor product factors every balanced functor to a
presentable stable infinity-category through a colimit-preserving functor. -/
theorem exists_factor {A M N T : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {l : N ⟶ A}
    {P : pullback r l ⟶ T} (h : IsStableRelativeTensor.{w} p r l P) (E : SSet.{u})
    (hE : E.Quasicategory) (hp : IsPresentable.{w} E) (hs : SSet.IsStableCategory E)
    (P' : (balancedFunctors.{w} p r l E : SSet.{u}) _⦋0⦌) :
    ∃ F : T ⟶ E, SSet.PreservesSmallColimits.{w} F ∧
      ∃ e : ((ihom (pullback r l)).obj E) _⦋1⦌, IsInvertibleEdge (Edge.mk' e) ∧
        ((ihom (pullback r l)).obj E).δ 1 e = homVertexEquiv _ _ (P ≫ F) ∧
          ((ihom (pullback r l)).obj E).δ 0 e = P'.1 := by
  obtain ⟨R, hR, -, -, G, -, η, hη₀, hη₁, hη⟩ := h.2.2.2 E hE hp hs
  obtain ⟨F, hF⟩ := (homVertexEquiv T E).surjective (G.app _ P').1
  refine ⟨F, ?_, _, isInvertibleEdge_map (balancedFunctors.{w} p r l E).ι (hη P'), ?_, ?_⟩
  · have := (mem_cocontinuousFunctors_iff _).1 (G.app _ P').2
    rwa [← hF, Equiv.symm_apply_apply] at this
  · refine (δ_naturality_apply _ 1 _).symm.trans ((congrArg _ ((δ_one_component η P').trans
      (congrArg (fun φ => φ.app _ P') hη₀))).trans ?_)
    refine (congrArg (fun φ => φ.app _ (G.app _ P')) hR).trans ?_
    exact (congrArg (((MonoidalClosed.pre P).app E).app _) hF.symm).trans
      rfl
  · exact (δ_naturality_apply _ 0 _).symm.trans (congrArg _ ((δ_zero_component η P').trans
      (congrArg (fun φ => φ.app _ P') hη₁)))

/-- Over the point acting on itself, every value of a balanced functor is initial. -/
theorem isHomInitial_of_balanced_point {E : SSet.{u}} [Quasicategory E]
    (hE : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{u} (K.obj n)), HasColimitsOfShape K E)
    {G : pullback (𝟙 (NDelta.{u} 1)) (𝟙 (NDelta.{u} 1)) ⟶ E}
    (hG : IsBalancedCocontinuous.{u} (𝟙 _) (𝟙 _) (𝟙 _) G) (v : _) :
    IsHomInitial E (G.app (op ⦋0⦌) v) := by
  let φ := barToBase (𝟙 (NDelta.{u} 1)) (𝟙 _) (𝟙 _)
  have : IsIso φ := by unfold φ barToBase; infer_instance
  let z₀ : (NDelta.{u} 1) _⦋0⦌ := NDelta.pt fun _ => ⦋0⦌
  let w : (fibre φ z₀ : SSet.{u}) _⦋0⦌ :=
    ⟨(inv φ).app _ z₀, (vertex_mem_fibre_iff _ _ _).2 (app_app_inv φ z₀)⟩
  obtain ⟨H, hH, hGH⟩ := hG.2
  have hw : IsHomInitial E (G.app _ w.1) := by
    have h := EnvelopingAlgebraSanity.isHomInitial_app_of_isTerminal
      (EnvelopingAlgebraSanity.isTerminalFibre (𝟙 (NDelta.{u} 1) ≫ 𝟙 _) z₀) hH
      ((barEnds (𝟙 _) (𝟙 _) (𝟙 _)).app _ w)
    have hc := AreNaturallyEquivalent.comp_left hGH.symm (SSet.const w : Δ[0] ⟶ _)
    have := EnvelopingAlgebraSanity.isHomInitial_of_invertible hE
      (by rw [const_comp, SSet.yonedaEquiv_const]; exact h) hc
    rwa [const_comp, SSet.yonedaEquiv_const] at this
  obtain ⟨n, hn⟩ := nerveEquiv.symm.surjective (φ.app _ v)
  let g : n ⟶ nerveEquiv z₀ := (show (nerveEquiv z₀).unop ⟶ n.unop from fun _ =>
    SimplexCategory.const _ _ 0).op
  let ψ : NDelta.{u} 1 ⟶ pullback (𝟙 (NDelta.{u} 1)) (𝟙 _) := inv φ
  let d : (NDelta.{u} 1) _⦋0⦌ := nerveEquiv.symm n
  let c : (NDelta.{u} 1) _⦋0⦌ := nerveEquiv.symm (nerveEquiv z₀)
  let e : Edge (ψ.app _ d) (ψ.app _ c) := Edge.map (nerve.edgeMk g) ψ
  have hv : ψ.app _ d = v :=
    (congrArg (ψ.app _) hn).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.hom_inv_id φ) _) v)
  have hz : ψ.app _ c = w.1 := congrArg (ψ.app _) (nerveEquiv.symm_apply_apply z₀)
  have he : IsInvertibleEdge (e.map G) :=
    isInvertibleEdge_of_edge_eq (f := Edge.mk' (G.app _ e.edge)) rfl
      (hG.1 _ (isCoCartesianEdge_of_isIso φ _))
  have h := EnvelopingAlgebraSanity.isHomInitial_of_invertible hE
    (f := SSet.const (G.app _ (ψ.app _ c)))
    (by rw [SSet.yonedaEquiv_const, hz]; exact hw)
    (EnvelopingAlgebraSanity.areNaturallyEquivalent_const _ he).symm
  rwa [SSet.yonedaEquiv_const, hv] at h

/-- **An example.**  The zero category is presentable and stable, and the map to it from the bar
construction of the point exhibits it as the tensor product of the point with itself over the
point. -/
theorem isStableRelativeTensor_point :
    IsStableRelativeTensor.{u} (𝟙 (NDelta.{u} 1)) (𝟙 (NDelta.{u} 1)) (𝟙 (NDelta.{u} 1))
      (ZeroCategory.isTerminalPoint.from _) := by
  have hT := ZeroCategory.isTerminalPoint.{u}
  have hbal : IsBalancedCocontinuous.{u} (𝟙 (NDelta.{u} 1)) (𝟙 _) (𝟙 _) (hT.from _) := by
    refine ⟨fun s _ => ?_, hT.from _, ZeroCategory.preservesColimitsInEachVariable _, ?_⟩
    · refine isInvertibleEdge_of_edge_eq
        (f := Edge.id ((nerve PUnit.{u + 1}).δ 1 ((hT.from _).app _ s))) ?_ (isInvertibleEdge_id _)
      exact SSet.yonedaEquiv.symm.injective (hT.hom_ext _ _)
    · rw [hT.hom_ext (barEnds _ _ _ ≫ hT.from _)]
      exact areNaturallyEquivalent_refl _
  refine (isStableRelativeTensor_iff hbal).2
    ⟨⟨inferInstance, ZeroCategory.isPresentable⟩, ZeroCategory.isStableCategory,
      fun E _ hEp hEs => ?_⟩
  obtain ⟨z, hz, -⟩ := hEs.exists_zero
  have hE : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{u} (K.obj n)), HasColimitsOfShape K E :=
    fun _ hK => hasColimitsOfShape_of_isCocomplete hEp.1 hK
  have hc : SSet.PreservesSmallColimits.{u} (SSet.const z : nerve PUnit.{u + 1} ⟶ E) :=
    preservesSmallColimits_const_of_isHomInitial hz
  let x : (cocontinuousFunctors.{u} (nerve PUnit.{u + 1}) E : SSet.{u}) _⦋0⦌ :=
    ⟨homVertexEquiv _ E (SSet.const z), (mem_cocontinuousFunctors_iff _).2
      (by rwa [Equiv.symm_apply_apply])⟩
  refine isEquivalence_of_initialValued ⟨x.1, (vertex_mem_fullSubcomplex_iff _).1 x.2⟩
    ⟨((balancedRestriction hbal E).app _ x).1,
      (vertex_mem_fullSubcomplex_iff _).1 ((balancedRestriction hbal E).app _ x).2⟩
    (fun F hF a => ?_) (fun F hF b => ?_) (balancedRestriction hbal E)
  · exact isHomInitial_app_of_preservesSmallColimits
      ((mem_cocontinuousFunctors_iff F).1 ((vertex_mem_fullSubcomplex_iff _).2 hF))
      (isZeroVertex_of_isTerminal hT a).1
  · exact isHomInitial_of_balanced_point hE hF b

/-- **The universal property has content.**  A functor with a zero object as its only value
exhibits a relative tensor product only if every object of its target is initial. -/
theorem isHomInitial_of_isStableRelativeTensor_const {A M N T : SSet.{u}}
    {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {l : N ⟶ A} {z : T _⦋0⦌} (hz : IsZeroVertex T z)
    (h : IsStableRelativeTensor.{w} p r l (SSet.const z)) (t : T _⦋0⦌) : IsHomInitial T t := by
  obtain ⟨⟨hq, hp⟩, hs, -, -⟩ := id h
  have he : AreNaturallyEquivalent (𝟙 T) (SSet.const z) :=
    h.areNaturallyEquivalent hp hs (PresentableObj.preservesSmallColimits_id T)
      (preservesSmallColimits_const_of_isHomInitial hz.1)
      (by rw [Category.comp_id, comp_const]; exact areNaturallyEquivalent_refl _)
  let pt : T ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from T
  have hpt : IsEquivalence pt :=
    ⟨hq, HomInitial.quasicategory_point, SSet.const z, by rwa [comp_const], by
      rw [stdSimplex.isTerminalObj₀.hom_ext ((SSet.const z : Δ[0] ⟶ T) ≫ pt) (𝟙 _)]
      exact areNaturallyEquivalent_refl _⟩
  refine (hpt.isStronglyInitial_of_app (x := t) ?_).isHomInitial
  exact fun n σ _ => ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩


section RealAction

open FurtherTheory.StableRelativeTensor FurtherTheory.StableRelativeTensor.OrderedBar
open MonoidBar OrderedAction

attribute [local instance] isOrderedSMul_self

/-- Multiplication is monotone in two variables. -/
theorem mul_mono_enat (x x' y y' : ℕ∞) (hx : x ≤ x') (hy : y ≤ y') : x * y ≤ x' * y' :=
  mul_le_mul' hx hy

/-- Zero or one times the second variable is monotone in two variables. -/
theorem signMul_mono (x x' y y' : ℕ∞) (hx : x ≤ x') (hy : y ≤ y') :
    (if x = 0 then 0 else 1) * y ≤ (if x' = 0 then (0 : ℕ∞) else 1) * y' := by
  refine mul_le_mul' ?_ hy
  rcases eq_or_ne x 0 with rfl | h
  · simp
  · have h' : x' ≠ 0 := fun h' => h (le_zero_iff.1 (h' ▸ hx))
    simp [h, h']

/-- The action of the extended natural numbers on themselves preserves colimits in each
variable. -/
theorem preservesColimits_smulMap_enat :
    PreservesColimitsInEachVariable.{1} (smulMap ℕ∞ ℕ∞) :=
  LeftTensoredSanity.isPresentablyLeftTensored_enat.2.2 _ (isActionFunctor_smulMap ℕ∞ ℕ∞)

/-- **A real action.**  With the extended natural numbers under multiplication acting on
themselves from both sides, multiplication is balanced, it preserves colimits in each variable
over every `[n]`, and it lies in the infinity-category of balanced functors. -/
theorem mul_balanced_enat :
    IsBalancedCocontinuous.{1} (orderedBarProj ℕ∞) (rightProj ℕ∞) (proj ℕ∞ ℕ∞)
        (cutMap mul_mono_enat) ∧
      (∀ n, PreservesColimitsAtLevel.{1} (orderedBarProj ℕ∞) (rightProj ℕ∞) (proj ℕ∞ ℕ∞) n
        (cutMap mul_mono_enat)) ∧
      homVertexEquiv _ _ (cutMap mul_mono_enat) ∈
        (balancedFunctors.{1} (orderedBarProj ℕ∞) (rightProj ℕ∞) (proj ℕ∞ ℕ∞)
          (nerve ℕ∞)).obj (op ⦋0⦌) := by
  have h : IsBalancedCocontinuous.{1} (orderedBarProj ℕ∞) (rightProj ℕ∞) (proj ℕ∞ ℕ∞)
      (cutMap mul_mono_enat) :=
    isBalancedCocontinuous_cutMap mul_mono_enat (fun x a y => mul_assoc x a y)
      (fun y S b hb => by
        simp only [mul_comm _ y]
        exact LeftTensoredSanity.isLUB_mul_left y hb)
      fun x S b hb => LeftTensoredSanity.isLUB_mul_left x hb
  refine ⟨h, fun n => preservesColimitsAtLevel
    (OrderedElements.isCoCartesianFibration_nerveMap_π _)
    (OrderedElements.isCoCartesianFibration_nerveMap_π (rightFunctor ℕ∞))
    (OrderedElements.isCoCartesianFibration_nerveMap_π (actFunctor ℕ∞ ℕ∞))
    (isCoCartesianEdge_proj ℕ∞ ℕ∞) regularBar_setting.1 regularBar_setting.2
    (isActionFunctor_smulMap ℕ∞ ℕ∞) preservesColimits_smulMap_enat h n,
    (vertex_mem_fullSubcomplex_iff _).2 ?_⟩
  rw [Set.mem_ofPred_eq, Equiv.symm_apply_apply]
  exact h

/-- **Balancing has content over a real action.**  `(x, y) ↦ sign x * y` preserves colimits in
each variable and gives the values of a functor on the bar construction over `[0]`, and that
functor is neither balanced nor among the balanced functors. -/
theorem signMul_not_balanced_enat :
    (∃ H, PreservesColimitsInEachVariable.{1} H ∧
      AreNaturallyEquivalent
        ((fibre (barToBase (orderedBarProj ℕ∞) (rightProj ℕ∞) (proj ℕ∞ ℕ∞))
          (NDelta.pt fun _ => ⦋0⦌)).ι ≫ cutMap signMul_mono)
        (barEnds (orderedBarProj ℕ∞) (rightProj ℕ∞) (proj ℕ∞ ℕ∞) ≫ H)) ∧
      ¬ IsBalancedCocontinuous.{1} (orderedBarProj ℕ∞) (rightProj ℕ∞) (proj ℕ∞ ℕ∞)
        (cutMap signMul_mono) ∧
      homVertexEquiv _ _ (cutMap signMul_mono) ∉
        (balancedFunctors.{1} (orderedBarProj ℕ∞) (rightProj ℕ∞) (proj ℕ∞ ℕ∞)
          (nerve ℕ∞)).obj (op ⦋0⦌) := by
  have hn : ¬ IsBalancedCocontinuous.{1} (orderedBarProj ℕ∞) (rightProj ℕ∞) (proj ℕ∞ ℕ∞)
      (cutMap signMul_mono) := fun h =>
    not_inverts_cutMap signMul_mono (x := (1 : ℕ∞)) (a := 2) (y := 1) (by simp) h.1
  refine ⟨⟨pairMap signMul_mono, preservesColimitsInEachVariable_pairMap _ (fun y S b hb => ?_)
      (fun x S b hb => LeftTensoredSanity.isLUB_mul_left _ hb),
    (fibre_ι_cutMap signMul_mono) ▸ areNaturallyEquivalent_refl _⟩, hn, fun h => hn ?_⟩
  · refine ⟨Set.forall_mem_image.2 fun x hx => signMul_mono _ _ _ _ (hb.1 hx) le_rfl,
      fun c hc => ?_⟩
    rcases eq_or_ne b 0 with rfl | hb0
    · simp
    obtain ⟨x, hx, hx0⟩ : ∃ x ∈ S, x ≠ 0 := by
      by_contra! h0
      exact hb0 (le_zero_iff.1 (hb.2 fun x hx => (h0 x hx).le))
    simpa [hb0, hx0] using hc ⟨x, hx, rfl⟩
  · have := (vertex_mem_fullSubcomplex_iff _).1 h
    rwa [Set.mem_ofPred_eq, Equiv.symm_apply_apply] at this

/-- The extended natural numbers acting on themselves from both sides are in the setting in
which clause (ii) of Lemma 4.8.4.3 at every `[n]` reduces to `[0]`. -/
theorem isBalancedCocontinuous_iff_enat {E : SSet.{0}} [Quasicategory E]
    (G : pullback (rightProj ℕ∞) (proj ℕ∞ ℕ∞) ⟶ E) :
    IsBalancedCocontinuous.{1} (orderedBarProj ℕ∞) (rightProj ℕ∞) (proj ℕ∞ ℕ∞) G ↔
      (∀ e, IsCoCartesianEdge (barToBase (orderedBarProj ℕ∞) (rightProj ℕ∞) (proj ℕ∞ ℕ∞)) e →
          IsInvertibleEdge (Edge.mk' (G.app _ e))) ∧
        ∀ n, PreservesColimitsAtLevel.{1} (orderedBarProj ℕ∞) (rightProj ℕ∞) (proj ℕ∞ ℕ∞) n G :=
  isBalancedCocontinuous_iff_forall_level (OrderedElements.isCoCartesianFibration_nerveMap_π _)
    (OrderedElements.isCoCartesianFibration_nerveMap_π (rightFunctor ℕ∞))
    (OrderedElements.isCoCartesianFibration_nerveMap_π (actFunctor ℕ∞ ℕ∞))
    (isCoCartesianEdge_rightProj ℕ∞) (isCoCartesianEdge_proj ℕ∞ ℕ∞) (isIsofibration_proj ℕ∞ ℕ∞)
    (isEquivalence_barEnds ℕ∞) (isActionFunctor_smulMap ℕ∞ ℕ∞) preservesColimits_smulMap_enat G

section Setting

variable {A M N : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {l : N ⟶ A}

variable (p r l) in
/-- The two clauses of the source: a functor out of the bar construction inverts the coCartesian
edges, and it preserves colimits separately in each variable over every `[n]`. -/
def HasSourceClauses {E : SSet.{u}} (G : pullback r l ⟶ E) : Prop :=
  (∀ e, IsCoCartesianEdge (barToBase p r l) e → IsInvertibleEdge (Edge.mk' (G.app _ e))) ∧
    ∀ n, PreservesColimitsAtLevel.{w} p r l n G

/-- **The source's clauses.**  For tensored infinity-categories whose left action preserves
colimits in each variable, balanced means: inverts coCartesian edges and preserves colimits
separately in each variable over every `[n]`. -/
theorem isBalancedCocontinuous_iff_source (hp : IsCoCartesianFibration p)
    (hr : IsCoCartesianFibration (r ≫ p)) (hl : IsCoCartesianFibration (l ≫ p))
    (hrc : ∀ e, IsCoCartesianEdge (r ≫ p) e → IsCoCartesianEdge p (r.app _ e))
    (hlc : ∀ e, IsCoCartesianEdge (l ≫ p) e → IsCoCartesianEdge p (l.app _ e))
    (hiso : IsIsofibration l) (hends : IsEquivalence (barEnds p r l))
    {T : (deltaUnderlying 1 p : SSet.{u}) ⊗ (tensoredUnderlying p l : SSet.{u}) ⟶
      (tensoredUnderlying p l : SSet.{u})}
    (hT : IsActionFunctor p l T) (hTc : PreservesColimitsInEachVariable.{w} T)
    {E : SSet.{u}} [Quasicategory E] (G : pullback r l ⟶ E) :
    IsBalancedCocontinuous.{w} p r l G ↔ HasSourceClauses.{w} p r l G :=
  isBalancedCocontinuous_iff_forall_level hp hr hl hrc hlc hiso hends hT hTc G

/-- **Fullness.**  Every edge between two balanced functors lies among the balanced functors. -/
theorem edge_mem_balancedFunctors {E : SSet.{u}} {a b : ((ihom (pullback r l)).obj E) _⦋0⦌}
    (g : Edge a b) (ha : a ∈ (balancedFunctors.{w} p r l E).obj (op ⦋0⦌))
    (hb : b ∈ (balancedFunctors.{w} p r l E).obj (op ⦋0⦌)) :
    g.edge ∈ (balancedFunctors.{w} p r l E).obj (op ⦋1⦌) :=
  mem_fullSubcomplex_of_edge g ((vertex_mem_fullSubcomplex_iff _).1 ha)
    ((vertex_mem_fullSubcomplex_iff _).1 hb)

/-- The balanced functors into an infinity-category form an infinity-category. -/
theorem quasicategory_balanced (E : SSet.{u}) [Quasicategory E] :
    Quasicategory (balancedFunctors.{w} p r l E : SSet.{u}) :=
  quasicategory_fullSubcomplex _

/-- Two tensor products are equivalent compatibly with their universal functors. -/
theorem unique {T T' : SSet.{u}} {P : pullback r l ⟶ T} {P' : pullback r l ⟶ T'}
    (h : IsStableRelativeTensor.{w} p r l P) (h' : IsStableRelativeTensor.{w} p r l P') :
    ∃ φ : T ⟶ T', IsEquivalence φ ∧ AreNaturallyEquivalent (P ≫ φ) P' := by
  obtain ⟨φ, -, hφ⟩ := h.exists_isEquivalence h'
  exact ⟨φ, hφ⟩

end Setting

/-- **Equivalent models count.**  Two isomorphic zero objects exhibit the tensor product of the
point with itself over the point as well as one. -/
theorem isStableRelativeTensor_two_zeros :
    IsStableRelativeTensor.{0} (𝟙 (NDelta.{0} 1)) (𝟙 (NDelta.{0} 1)) (𝟙 (NDelta.{0} 1))
      (SSet.const (nerveEquiv.symm (Codiscrete.mk true)) : _ ⟶ nerve (Codiscrete Bool)) := by
  let z : (nerve (Codiscrete Bool)) _⦋0⦌ := nerveEquiv.symm (Codiscrete.mk true)
  have hz : ∀ x : (nerve (Codiscrete Bool)) _⦋0⦌, IsHomInitial _ x :=
    StableTensorProductSanity.isHomInitial_indiscrete
  have hbal : IsBalancedCocontinuous.{0} (𝟙 (NDelta.{0} 1)) (𝟙 _) (𝟙 _)
      (SSet.const z : _ ⟶ nerve (Codiscrete Bool)) := by
    refine ⟨fun e _ => isInvertibleEdge_of_edge_eq (f := Edge.id z) rfl (isInvertibleEdge_id _),
      SSet.const z, ⟨fun y => ?_, fun x => ?_⟩, ?_⟩
    · erw [comp_const]; exact preservesSmallColimits_const_of_isHomInitial (hz z)
    · erw [comp_const]; exact preservesSmallColimits_const_of_isHomInitial (hz z)
    · rw [comp_const, comp_const]
      exact areNaturallyEquivalent_refl _
  refine (isStableRelativeTensor_iff hbal).2
    ⟨⟨inferInstance, PresentableCategorySanity.isPresentable_of_contractible
      (StableTensorProductSanity.trivialFibrations_toUnit_indiscrete true)⟩,
      SSet.ChaoticNerve.isStableCategory_chaotic' true, fun E _ hEp hEs => ?_⟩
  obtain ⟨o, ho, -⟩ := hEs.exists_zero
  have hE : ∀ (K : SSet.{0}) (_ : ∀ n, Small.{0} (K.obj n)), HasColimitsOfShape K E :=
    fun _ hK => hasColimitsOfShape_of_isCocomplete hEp.1 hK
  have hc : SSet.PreservesSmallColimits.{0} (SSet.const o : nerve (Codiscrete Bool) ⟶ E) :=
    preservesSmallColimits_const_of_isHomInitial ho
  let x : (cocontinuousFunctors.{0} (nerve (Codiscrete Bool)) E : SSet.{0}) _⦋0⦌ :=
    ⟨homVertexEquiv _ E (SSet.const o), (mem_cocontinuousFunctors_iff _).2
      (by rwa [Equiv.symm_apply_apply])⟩
  refine isEquivalence_of_initialValued ⟨x.1, (vertex_mem_fullSubcomplex_iff _).1 x.2⟩
    ⟨((balancedRestriction hbal E).app _ x).1,
      (vertex_mem_fullSubcomplex_iff _).1 ((balancedRestriction hbal E).app _ x).2⟩
    (fun F hF a => ?_) (fun F hF b => ?_) (balancedRestriction hbal E)
  · exact isHomInitial_app_of_preservesSmallColimits
      ((mem_cocontinuousFunctors_iff F).1 ((vertex_mem_fullSubcomplex_iff _).2 hF)) (hz a)
  · exact isHomInitial_of_balanced_point hE hF b

/-- **Not only the equivalences.**  The natural transformation from the constant `False` to
conjunction is an edge among the balanced functors, and it is not invertible. -/
theorem exists_edge_not_invertible :
    ∃ e : ((ihom (pullback (snd (nerve Prop) (NDelta.{0} 1)) (snd (nerve Prop) (NDelta.{0} 1)))).obj
        (nerve Prop)) _⦋1⦌,
      e ∈ (balancedFunctors.{1} (𝟙 (NDelta.{0} 1)) (snd (nerve Prop) _) (snd (nerve Prop) _)
        (nerve Prop)).obj (op ⦋1⦌) ∧ ¬ IsInvertibleEdge (Edge.mk' e) := by
  obtain ⟨-, hG, -⟩ := inf_balanced_not_tensor
  let B := pullback (snd (nerve Prop) (NDelta.{0} 1)) (snd (nerve Prop) (NDelta.{0} 1))
  let G : B ⟶ nerve Prop :=
    lift (pullback.fst _ _ ≫ fst _ _) (pullback.snd _ _ ≫ fst _ _) ≫ MeetFam.infMap Prop
  let o : (nerve Prop) _⦋0⦌ := nerveEquiv.symm False
  have ho : IsHomInitial (nerve Prop) o := (isHomInitial_nerve_iff_isInitial _).2
    ⟨IsInitial.ofUniqueHom (fun _ => homOfLE fun h => h.elim) fun _ _ => Subsingleton.elim _ _⟩
  have h0 : IsBalancedCocontinuous.{1} (𝟙 (NDelta.{0} 1)) (snd (nerve Prop) _)
      (snd (nerve Prop) _) (SSet.const o : B ⟶ nerve Prop) := by
    refine ⟨fun e _ => isInvertibleEdge_of_edge_eq (f := Edge.id o) rfl (isInvertibleEdge_id _),
      SSet.const o, ⟨fun y => ?_, fun x => ?_⟩, ?_⟩
    · erw [comp_const]; exact preservesSmallColimits_const_of_isHomInitial ho
    · erw [comp_const]; exact preservesSmallColimits_const_of_isHomInitial ho
    · rw [comp_const, comp_const]; exact areNaturallyEquivalent_refl _
  let φ : Δ[1] ⟶ nerve Prop := SSet.yonedaEquiv.symm
    (ComposableArrows.mk₁ (homOfLE (show False ≤ True from fun h => h.elim)))
  let η : B ⊗ Δ[1] ⟶ nerve Prop := lift (fst _ _ ≫ G) (snd _ _ ≫ φ) ≫ MeetFam.infMap Prop
  have hv : ∀ (b : B _⦋0⦌) (i : Δ[1] _⦋0⦌), nerveEquiv (η.app _ (b, i)) =
      (nerveEquiv (G.app _ b) ⊓ nerveEquiv (φ.app _ i)) := fun b i =>
    MeetFam.nerveEquiv_infMap_app _
  have h₀ : ι₀ ≫ η = SSet.const o := nerve_hom_ext_of_isThin fun b => nerveEquiv.injective (by
    refine (congrArg (fun z => nerveEquiv (η.app _ z)) (show ι₀.app _ b = (b, _) from
      Prod.ext rfl rfl)).trans ((hv b _).trans ?_)
    refine Eq.trans ?_ (congrArg nerveEquiv (const_app_vertex o b)).symm
    exact eq_false fun h => h.2)
  have h₁ : ι₁ ≫ η = G := nerve_hom_ext_of_isThin fun b => nerveEquiv.injective (by
    refine (congrArg (fun z => nerveEquiv (η.app _ z)) (show ι₁.app _ b = (b, _) from
      Prod.ext rfl rfl)).trans ((hv b _).trans ?_)
    exact and_iff_left trivial |> propext)
  obtain ⟨e, he⟩ := exists_edge_of_homotopy η h₀ h₁
  refine ⟨e.edge, mem_fullSubcomplex_of_edge e ?_ ?_, fun hinv => ?_⟩
  · exact (show IsBalancedCocontinuous.{1} _ _ _ _ from by
      rw [show diagramVertex (SSet.const o : B ⟶ nerve Prop) =
        homVertexEquiv _ _ (SSet.const o) from rfl, Equiv.symm_apply_apply]
      exact h0)
  · exact (show IsBalancedCocontinuous.{1} _ _ _ _ from by
      rw [show diagramVertex G = homVertexEquiv _ _ G from rfl, Equiv.symm_apply_apply]
      exact hG)
  · obtain ⟨v, hv₁, hv₂⟩ := exists_app_of_isPullback (IsPullback.of_hasPullback
      (snd (nerve Prop) (NDelta.{0} 1)) (snd (nerve Prop) (NDelta.{0} 1))) (Δ := op ⦋0⦌)
      (nerveEquiv.symm True, NDelta.pt fun _ => ⦋0⦌)
      (nerveEquiv.symm True, NDelta.pt fun _ => ⦋0⦌) rfl
    have h := isInvertibleEdge_map (evalAt (nerve Prop) v) hinv
    rw [show (Edge.mk' e.edge).edge = e.edge from rfl, he] at h
    obtain ⟨g, -⟩ := h
    have hle := le_of_edge g.edge
    rw [g.src_eq, g.tgt_eq, δ_one_component, δ_zero_component, h₀, h₁] at hle
    have hG : nerveEquiv (G.app _ v) = (True ⊓ True : Prop) := by
      refine (MeetFam.nerveEquiv_infMap_app _).trans ?_
      exact congrArg₂ (· ⊓ ·) (congrArg (fun z => nerveEquiv z.1) hv₁)
        (congrArg (fun z => nerveEquiv z.1) hv₂)
    rw [hG, congrArg nerveEquiv (const_app_vertex o v)] at hle
    exact (hle ⟨trivial, trivial⟩ : False)

end RealAction

/-! ### The tensor product of the source -/

section Comparison

open FurtherTheory FurtherTheory.StableRelativeTensor

variable {A M N T : SSet.{w + 1}} {p : A ⟶ NDelta.{w + 1} 1} {r : M ⟶ A} {l : N ⟶ A}

/-- Let `A` act on `M` from the right and on `N` from the left, cocontinuously in each variable.
Then the balanced functors are those with the source's clauses. -/
theorem isBalancedCocontinuous_iff (hr : IsCocontinuouslyTensored.{w} (reversedMonoidal p) r)
    (hl : IsCocontinuouslyTensored.{w} p l) {E : SSet.{w + 1}} [Quasicategory E]
    (G : pullback r l ⟶ E) :
    IsBalancedCocontinuous.{w} p r l G ↔ HasSourceClauses.{w} p r l G := by
  obtain ⟨S, hS⟩ := exists_isActionFunctor_of_isLeftTensored hl.tensored
  exact isBalancedCocontinuous_iff_source hl.tensored.isDeltaMonoidal.isCoCartesianFibration
    (RightTensored.isCoCartesianFibration hr.tensored) hl.tensored.isCoCartesianFibration
    (RightTensored.isCoCartesianEdge_map hr.tensored) hl.tensored.isCoCartesianEdge_map
    hl.tensored.isIsofibration (isEquivalence_barEnds_of_isLeftTensored
      (RightTensored.isCoCartesianFibration hr.tensored) hl.tensored) hS (hl.action S hS) G

/-- They span the full subcategory that the source describes. -/
theorem balancedFunctors_eq_source (hr : IsCocontinuouslyTensored.{w} (reversedMonoidal p) r)
    (hl : IsCocontinuouslyTensored.{w} p l) (E : SSet.{w + 1}) [Quasicategory E] :
    balancedFunctors.{w} p r l E = fullSubcomplex _
      {x | HasSourceClauses.{w} p r l ((homVertexEquiv (pullback r l) E).symm x)} :=
  congrArg (fullSubcomplex _) (Set.ext fun _ => isBalancedCocontinuous_iff hr hl _)

/-- **The definition in the source's clauses.**  Then `P` exhibits the tensor product exactly when
it has the source's clauses and is universal for the functors into presentable stable
infinity-categories that have them. -/
theorem isStableRelativeTensor_iff_source
    (hr : IsCocontinuouslyTensored.{w} (reversedMonoidal p) r)
    (hl : IsCocontinuouslyTensored.{w} p l) (P : pullback r l ⟶ T) :
    IsStableRelativeTensor.{w} p r l P ↔
      (∃ _ : T.Quasicategory, IsPresentable.{w} T) ∧ SSet.IsStableCategory T ∧
        HasSourceClauses.{w} p r l P ∧
        ∀ (E : SSet.{w + 1}) (_ : E.Quasicategory), IsPresentable.{w} E → SSet.IsStableCategory E →
          let B := fullSubcomplex _
            {x | HasSourceClauses.{w} p r l ((homVertexEquiv (pullback r l) E).symm x)}
          ∃ R : (cocontinuousFunctors.{w} T E : SSet.{w + 1}) ⟶ (B : SSet.{w + 1}),
            R ≫ B.ι = (cocontinuousFunctors.{w} T E).ι ≫ (MonoidalClosed.pre P).app E ∧
              IsEquivalence R := by
  constructor
  · rintro ⟨⟨hT, hTp⟩, hs, hP, h⟩
    exact ⟨⟨hT, hTp⟩, hs, (isBalancedCocontinuous_iff hr hl P).1 hP, fun E hE hEp hEs =>
      balancedFunctors_eq_source hr hl E ▸ h E hE hEp hEs⟩
  · rintro ⟨⟨hT, hTp⟩, hs, hP, h⟩
    exact ⟨⟨hT, hTp⟩, hs, (isBalancedCocontinuous_iff hr hl P).2 hP, fun E hE hEp hEs =>
      balancedFunctors_eq_source hr hl E ▸ h E hE hEp hEs⟩

/-- **The universal property in the source's clauses.**  A tensor product factors every functor with
the source's clauses through a functor that preserves colimits, which is unique up to natural
equivalence. -/
theorem exists_unique_factor_source (hr : IsCocontinuouslyTensored.{w} (reversedMonoidal p) r)
    (hl : IsCocontinuouslyTensored.{w} p l) {P : pullback r l ⟶ T}
    (h : IsStableRelativeTensor.{w} p r l P) {E : SSet.{w + 1}} [Quasicategory E]
    (hEp : IsPresentable.{w} E) (hEs : SSet.IsStableCategory E) {G : pullback r l ⟶ E}
    (hG : HasSourceClauses.{w} p r l G) :
    ∃ φ : T ⟶ E, SSet.PreservesSmallColimits.{w} φ ∧ AreNaturallyEquivalent (P ≫ φ) G ∧
      ∀ ψ : T ⟶ E, SSet.PreservesSmallColimits.{w} ψ → AreNaturallyEquivalent (P ≫ ψ) G →
        AreNaturallyEquivalent φ ψ := by
  obtain ⟨φ, hφ, hφG⟩ := h.exists_factor hEp hEs ((isBalancedCocontinuous_iff hr hl G).2 hG)
  exact ⟨φ, hφ, hφG, fun ψ hψ hψG =>
    h.areNaturallyEquivalent hEp hEs hφ hψ (hφG.trans hψG.symm)⟩

/-- **The tensor product among all infinity-categories with small colimits.**  If it exists and is
presentable and stable, then a functor exhibits it exactly when it exhibits the tensor product among
presentable stable infinity-categories. -/
theorem isStableRelativeTensor_iff_isRelativeTensor {T' : SSet.{w + 1}} {Q : pullback r l ⟶ T'}
    (hQ : IsRelativeTensor.{w} p r l Q) (hT' : ∃ _ : T'.Quasicategory, IsPresentable.{w} T')
    (hs : SSet.IsStableCategory T') (P : pullback r l ⟶ T) :
    IsStableRelativeTensor.{w} p r l P ↔ IsRelativeTensor.{w} p r l P :=
  hQ.isStableRelativeTensor_iff hT' hs

/-- **The tensor product without an action.**  Let the point act on `M` from the right and on `N`
from the left, and let `U` and `V` be models of the two underlying infinity-categories.  Then the
tensor product over the point is the tensor product of `U` and `V` among presentable stable
infinity-categories. -/
theorem isStableRelativeTensor_iff_isStableTensorProduct {M N U V T : SSet.{u}}
    {p : NDelta.{u} 1 ⟶ NDelta.{u} 1} (hp : p = 𝟙 _) {r : M ⟶ NDelta.{u} 1} {l : N ⟶ NDelta.{u} 1}
    {R : (tensoredUnderlying p r : SSet.{u}) ⟶ U} {L : (tensoredUnderlying p l : SSet.{u}) ⟶ V}
    (hr : IsLeftTensored (reversedMonoidal p) r) (hl : IsLeftTensored p l) (hR : IsEquivalence R)
    (hL : IsEquivalence L) {P : pullback r l ⟶ T} {H : U ⊗ V ⟶ T}
    (hH : AreNaturallyEquivalent ((fibre (barToBase p r l) (NDelta.pt fun _ => ⦋0⦌)).ι ≫ P)
      ((barEnds p r l ≫ (R ⊗ₘ L)) ≫ H)) :
    IsStableRelativeTensor.{w} p r l P ↔
      (∀ e, IsCoCartesianEdge (barToBase p r l) e → IsInvertibleEdge (Edge.mk' (P.app _ e))) ∧
        IsStableTensorProduct.{w} H := by
  subst hp
  exact FurtherTheory.isStableRelativeTensor_iff_isStableTensorProduct hr hl hR hL hH

end Comparison

/-! ### Sheaves on affine stacks -/

section Sheaves

open FurtherTheory DerivedGeometry DerivedGeometry.Prestack

/-- **Example.**  Let `X` and `Y` be prestacks with an initial point, such as affine ones.  Along a
map `f : X ⟶ Y` sheaves on `Y` act on sheaves on `X` from the right, and sheaves on `X` are the
tensor product of sheaves on `X` and on `Y` over sheaves on `Y`. -/
theorem exists_isStableRelativeTensor_sheaves {k : Type w} [CommRing k] {X Y : Prestack k}
    {x : (simplicialPointsOf X : SSet.{w + 1}) _⦋0⦌} (hx : IsStronglyInitial x)
    {y : (simplicialPointsOf Y : SSet.{w + 1}) _⦋0⦌} (hy : IsStronglyInitial y) (f : X ⟶ Y) :
    ∃ P, IsStableRelativeTensor.{w} (associativeMonoidal (qcProj Y))
      (rightModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj X)) (qcMonoidalPullback f))
      (leftModuleOfFunctor.toAlgebra (associativeMonoidal (qcProj Y)) (𝟙 _))
      (T := deltaUnderlying 1 (associativeMonoidal (qcProj X))) P :=
  exists_isStableRelativeTensor_qc hx hy f

/-- **A tensor product that is not zero.**  Over a nonzero ring `k`, sheaves on `Spec k` are the
tensor product of themselves with themselves over themselves, and they are not all zero.  The
functor with a zero sheaf as its only value does not exhibit them as the tensor product. -/
theorem isStableRelativeTensor_sheaves_point (k : Type w) [CommRing k] [Nontrivial k] :
    let q := associativeMonoidal (qcProj (Prestack.point k))
    let r := rightModuleOfFunctor.toAlgebra q (qcMonoidalPullback (𝟙 (Prestack.point k)))
    let l := leftModuleOfFunctor.toAlgebra q (𝟙 _)
    let T : SSet.{w + 1} := deltaUnderlying 1 q
    (∃ P : pullback r l ⟶ T, IsStableRelativeTensor.{w} q r l P) ∧ (∃ t, ¬ IsHomInitial T t) ∧
      ∀ z, IsZeroVertex T z →
        ¬ IsStableRelativeTensor.{w} q r l (SSet.const z : pullback r l ⟶ T) := by
  obtain ⟨v, hv, -⟩ := DerivedGeometry.FurtherTheory.exists_isStronglyInitial_point k
  obtain ⟨t, ht⟩ := exists_not_isHomInitial_qc_point k
  exact ⟨exists_isStableRelativeTensor_qc hv hv _, ⟨t, ht⟩, fun _ hz h =>
    ht (isHomInitial_of_isStableRelativeTensor_const hz h t)⟩

end Sheaves

end InfinityCat.StableRelativeTensorSanity
