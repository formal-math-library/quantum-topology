import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.Cocones
import Canon.Lemmas.InfinityCat.FunctorColimit
import Canon.Lemmas.InfinityCat.FunctorSmallColimits
import Canon.Lemmas.InfinityCat.OverSliceColimit
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.Trivial
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoconeVertices
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitColumn

/-!
# Colimits over a product as iterated colimits

Let an `L`-shaped diagram of `K`-shaped diagrams be given, with a colimit `p̂` that is computed at
every vertex of `K`.  Then `p̂` has a colimit if and only if the diagram on `K ⊗ L` has one: both
restrictions from the product of `K` with the cone on `L` are trivial fibrations on cocones.

See more: Lurie, *Higher topos theory*, Lemma 4.3.3.9 and its use in Proposition 4.4.2.2.

## Main results

* `InfinityCat.exists_isColimitCocone_cone_iff`: diagrams on the product with a cone.
* `InfinityCat.exists_isColimitCocone_tensor_iff`: iterated colimits.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite Limits SSet
open CartesianMonoidalCategory (fst snd lift)

namespace InfinityCat

variable {K L Y : SSet.{u}} [SSet.Quasicategory Y]

omit [SSet.Quasicategory Y] in
/-- A diagram has a colimit exactly when its space of cocones has an initial vertex. -/
theorem exists_isColimitCocone_iff_isInitialVertex (p : K ⟶ Y) :
    (∃ (h : K ⊗ Δ[1] ⟶ Y) (x : Y _⦋0⦌), ι₀ ≫ h = p ∧ IsColimitCocone h x) ↔
      ∃ s : (coconeSpace_o p) _⦋0⦌, IsInitialVertex_o s := by
  constructor
  · rintro ⟨h, x, rfl, hx, hi⟩
    exact ⟨_, (isStronglyInitial_iff_isInitialVertex (altSlice.isoCoconeSpace _) _).1 hi⟩
  · rintro ⟨s, hs⟩
    obtain ⟨h, x, h₀, h₁, e⟩ :=
      altSlice.exists_eq_coconeVertexOf ((altSlice.isoCoconeSpace p).inv.app _ s)
    have hi : IsStronglyInitial ((altSlice.isoCoconeSpace p).inv.app _ s) := by
      refine (isStronglyInitial_iff_isInitialVertex (altSlice.isoCoconeSpace p) _).2 ?_
      rwa [← CategoryTheory.comp_apply, ← NatTrans.comp_app, Iso.inv_hom_id]
    rw [e] at hi
    subst h₀
    exact ⟨h, x, rfl, h₁, hi⟩

omit [SSet.Quasicategory Y] in
/-- A trivial fibration keeps and reflects the existence of initial vertices. -/
theorem exists_isInitialVertex_iff_of_rlp {E B : SSet.{u}} {q : E ⟶ B}
    (hq : (MorphismProperty.monomorphisms SSet.{u}).rlp q) :
    (∃ s : E _⦋0⦌, IsInitialVertex_o s) ↔ ∃ s : B _⦋0⦌, IsInitialVertex_o s := by
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨_, (isInitialVertex_map_iff_of_rlp hq s).2 hs⟩
  · rintro ⟨s, hs⟩
    obtain ⟨t, rfl⟩ := Canon.surjective_app_zero_of_rlp hq s
    exact ⟨t, (isInitialVertex_map_iff_of_rlp hq t).1 hs⟩

/-- Let a map on the product of `K` with the cone on `L` be a colimit cocone at each vertex of
`K`.  Then its restriction to the tip has a colimit exactly when its restriction to the base
has one. -/
theorem exists_isColimitCocone_cone_iff (G : K ⊗ cone L ⟶ Y)
    (hG : ∀ a : K _⦋0⦌, IsColimitCocone
      (cone.body L ≫ lift (SSet.const a) (𝟙 _) ≫ G) (G.app _ (a, cone.tip L))) :
    (∃ (h : K ⊗ Δ[1] ⟶ Y) (x : Y _⦋0⦌),
        ι₀ ≫ h = lift (𝟙 K) (SSet.const (cone.tip L)) ≫ G ∧ IsColimitCocone h x) ↔
      ∃ (h : (K ⊗ L) ⊗ Δ[1] ⟶ Y) (x : Y _⦋0⦌),
        ι₀ ≫ h = K ◁ cone.base L ≫ G ∧ IsColimitCocone h x := by
  rw [exists_isColimitCocone_iff_isInitialVertex, exists_isColimitCocone_iff_isInitialVertex]
  -- the tip
  let A : (K ⊗ cone L).Subcomplex := (⊤ : K.Subcomplex).prod (cone.tipPart L)
  let h : (K ⊗ cone L) ⊗ Δ[1] ⟶ K ⊗ cone L :=
    lift (fst _ _ ≫ fst _ _) (snd _ _ ▷ Δ[1] ≫ cone.push L)
  have hh₀ : ι₀ ≫ h = 𝟙 _ := by
    rw [CartesianMonoidalCategory.comp_lift, ι₀_comp_assoc, cone.ι₀_push, Category.comp_id]
    exact CartesianMonoidalCategory.hom_ext _ _ (SSet.hom_ext fun _ ↦ rfl)
      (SSet.hom_ext fun _ ↦ rfl)
  have hhA : A.unionProd Λ[1, Fin.last 1] ≤ A.preimage h := by
    rintro m ⟨⟨a, x⟩, e⟩ hz
    refine ⟨trivial, cone.tipPart_unionProd_le L m (?_ :
      ((x, e) : (cone L ⊗ Δ[1]).obj m) ∈ _)⟩
    rcases hz with ⟨-, he⟩ | ⟨⟨-, hx⟩, -⟩
    exacts [Or.inl ⟨trivial, he⟩, Or.inr ⟨hx, trivial⟩]
  let j : K ⟶ (A : SSet.{u}) := Subcomplex.lift (lift (𝟙 K) (SSet.const (cone.tip L))) (by
    rintro m - ⟨a, rfl⟩
    exact ⟨trivial, fun i ↦ rfl⟩)
  have : IsIso j := ⟨A.ι ≫ fst _ _, SSet.hom_ext fun _ ↦ rfl, SSet.hom_ext fun m ↦
    ConcreteCategory.hom_ext _ _ fun ⟨⟨a, x⟩, hx⟩ ↦ by
      refine Subtype.ext ?_
      exact Prod.ext (α := K.obj m) rfl (cone.eq_tip_of_mem hx.2).symm⟩
  have e₀ : lift (𝟙 K) (SSet.const (cone.tip L)) ≫ G = j ≫ A.ι ≫ G := by
    rfl
  rw [e₀, ← exists_isInitialVertex_iff_of_rlp
      (coconeSpace_o.rlp_reindex j (rightAnodyne.of_isIso j) (A.ι ≫ G)),
    ← exists_isInitialVertex_iff_of_rlp
      (coconeSpace_o.rlp_reindex_of_deformation A h hh₀ hhA G)]
  -- the base
  refine exists_isInitialVertex_iff_of_rlp (q := coconeSpace_o.reindex (K ◁ cone.base L) G) ?_
  have hr : Subcomplex.range (K ◁ cone.base L) =
      (⊤ : K.Subcomplex).prod (Subcomplex.range (cone.base L)) := by
    ext m ⟨a, x⟩
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨trivial, y.2, congrArg Prod.snd hy⟩,
      fun ⟨_, l, hl⟩ ↦ ⟨(a, l), Prod.ext rfl hl⟩⟩
  have hvert : ∀ a : K _⦋0⦌, ExtendsCocones (Subcomplex.range (cone.base L))
      (lift (SSet.const a) (𝟙 _) ≫ G) := by
    intro a W W' b k k₀ k₁
    have ht : (lift (SSet.const a) (𝟙 (cone L)) ≫ G).app _ (cone.tip L) =
        G.app _ (a, cone.tip L) :=
      congrArg (G.app _) (Prod.ext (SSet.const_app_vertex a (cone.tip L)) rfl)
    have := cone.rlp_reindex_base _
      (ht.symm ▸ isColimitCocone_iff_isColimitCylinder.1 (hG a)) W'.ι
      (inferInstanceAs (Mono _))
    exact coconeSpace_o.exists_coconeExtension_of_hasLiftingProperty _ _ W' b k k₀ k₁
  have : Mono (K ◁ cone.base L) := by
    have : ∀ m, Mono ((K ◁ cone.base L).app m) := fun m ↦ (mono_iff_injective _).2 fun x y hxy ↦
      Prod.ext (congrArg Prod.fst hxy :) ((mono_iff_injective ((cone.base L).app m)).1
        inferInstance (congrArg Prod.snd hxy :))
    exact NatTrans.mono_of_mono_app _
  exact coconeSpace_o.rlp_reindex_of_extension _ G fun n ↦ by
    rw [hr]
    exact extendsCocones_top_prod hvert ∂Δ[n]

/-- **Iterated colimits.**  An `L`-shaped diagram of `K`-shaped diagrams with a colimit `p̂`
computed at every vertex of `K` has a colimit as a diagram on `K ⊗ L` exactly when `p̂` has
one. -/
theorem exists_isColimitCocone_tensor_iff (k : L ⊗ Δ[1] ⟶ (ihom K).obj Y)
    {x : ((ihom K).obj Y) _⦋0⦌} (hx : ι₁ ≫ k = SSet.const x)
    (hk : ∀ a : K _⦋0⦌,
      IsColimitCocone (k ≫ SSet.evalAt Y a) ((SSet.evalAt Y a).app _ x)) :
    (∃ (h : K ⊗ Δ[1] ⟶ Y) (y : Y _⦋0⦌), ι₀ ≫ h = homOfVertex x ∧ IsColimitCocone h y) ↔
      ∃ (h : (K ⊗ L) ⊗ Δ[1] ⟶ Y) (y : Y _⦋0⦌),
        ι₀ ≫ h = MonoidalClosed.uncurry (ι₀ ≫ k) ∧ IsColimitCocone h y := by
  let g : cone L ⟶ (ihom K).obj Y := cone.desc k x hx
  let G : K ⊗ cone L ⟶ Y := MonoidalClosed.uncurry g
  have hg : g.app _ (cone.tip L) = x := cone.desc_tip k x hx
  have e₀ : homOfVertex x = lift (𝟙 K) (SSet.const (cone.tip L)) ≫ G := by
    rw [← hg]
    exact homOfVertex_app_eq g (cone.tip L)
  have e₁ : MonoidalClosed.uncurry (ι₀ ≫ k) = K ◁ cone.base L ≫ G := by
    rw [← MonoidalClosed.uncurry_natural_left, Category.assoc, cone.body_desc]
  rw [e₀, e₁]
  refine exists_isColimitCocone_cone_iff G fun a ↦ ?_
  have e : lift (SSet.const a) (𝟙 _) ≫ G = g ≫ SSet.evalAt Y a := (comp_evalAt g a).symm
  have ev : G.app _ (a, cone.tip L) = (SSet.evalAt Y a).app _ x := by
    have := congrArg (fun φ : cone L ⟶ Y => φ.app _ (cone.tip L)) e
    have hp : ((lift (SSet.const a) (𝟙 (cone L))).app _ (cone.tip L) : (K ⊗ cone L) _⦋0⦌) =
        (a, cone.tip L) := Prod.ext (SSet.const_app_vertex a (cone.tip L)) rfl
    refine (congrArg (G.app _) hp).symm.trans (this.trans ?_)
    exact congrArg ((SSet.evalAt Y a).app _) hg
  rw [e, ev, ← Category.assoc, cone.body_desc]
  exact hk a

end InfinityCat
