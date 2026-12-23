import Canon.AlgebraicTopology.Quasicategory.Presentable.Tensor
import Canon.Lemmas.InfinityCat.Limits.DiscreteLimit
import Canon.Lemmas.InfinityCat.Limits.FunctorLimit
import Canon.Lemmas.InfinityCat.Limits.LimitInterchange
import Canon.Lemmas.SatakeTheory.Unique.Cobar.HomotopyLimit

/-!
# Product cones are limits of discrete diagrams

A cone over a discrete diagram in the homotopy category of a quasicategory is a product cone, that
is, stays a limit in the homotopy category of every functor quasicategory, exactly when the cone of
the quasicategory that gives it is a limit cone.  So a functor that preserves limits of finite
discrete diagrams preserves product cones, and carries commutative monoid objects to commutative
monoid objects.

See more: Lurie, *Higher topos theory*, Section 4.4.1.

## Main results

* `ComplementaryLemmas.isFinalCone_iff_forall_isHomotopyProduct`: limits of discrete diagrams, read in
  homotopy categories.
* `ComplementaryLemmas.isProductCone_edgeFan_iff_isFinalCone`: product cones are limit cones.
* `ComplementaryLemmas.preservesProductCones_of_isFinalCone`: functors that preserve them.
-/

universe u v w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat InfinityCat.DiscreteDiagram SatakeTheory
open InfinityCat.MapEdge (cls component)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace ComplementaryLemmas

/-- A cone over a discrete diagram is a limit exactly when morphisms into its apex are families of
morphisms into the diagram. -/
theorem nonempty_isLimit_iff_bijective {C : Type u} [Category.{v} C] {ι : Type w}
    {D : Discrete ι ⥤ C} (c : Cone D) :
    Nonempty (IsLimit c) ↔
      ∀ z, Function.Bijective fun (f : z ⟶ c.pt) (i : ι) => f ≫ c.π.app ⟨i⟩ := by
  refine ⟨fun ⟨hc⟩ z => ⟨fun f g h => hc.hom_ext fun i => congrFun h i.as, fun m => ?_⟩,
    fun h => ?_⟩
  · exact ⟨hc.lift ⟨z, Discrete.natTrans fun i => m i.as⟩, funext fun i => hc.fac _ _⟩
  · choose l hl using fun s : Cone D => (h s.pt).2 fun i => s.π.app ⟨i⟩
    exact ⟨⟨l, fun s i => congrFun (hl s) i.as,
      fun s m hm => (h s.pt).1 ((funext fun i => hm ⟨i⟩).trans (hl s).symm)⟩⟩

section Discrete

variable {S : Type u} {C : SSet.{u}} {x : C _⦋0⦌} {a : S → C _⦋0⦌} {h : sset S ⊗ Δ[1] ⟶ C}

/-- Discrete simplicial sets have no nondegenerate simplices of positive dimension. -/
instance (S : Type u) : (sset S).HasDimensionLT 1 := ⟨fun n hn => by
  refine Set.eq_univ_of_forall fun x => ?_
  have : Epi ((⦋n⦌ : SimplexCategory).const ⦋0⦌ 0) := by
    rw [SimplexCategory.epi_iff_surjective]
    exact fun y => ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩
  rw [mem_degenerate_iff]
  exact ⟨0, hn, (⦋n⦌ : SimplexCategory).const ⦋0⦌ 0, inferInstance, x, rfl⟩⟩

/-- The images of a family of vertices. -/
theorem discreteHom_comp {Y : SSet.{u}} (a : S → C _⦋0⦌) (F : C ⟶ Y) :
    hom a ≫ F = hom fun s => F.app _ (a s) :=
  DiscreteDiagram.hom_ext fun s => (congrArg (F.app _) (hom_app_zero a s)).trans
    (hom_app_zero (fun s => F.app _ (a s)) s).symm

/-- A family of edges forms a product as soon as the edges of constant maps from the point do. -/
theorem isHomotopyProduct_of_map_constFunctor {e : ∀ s, Edge x (a s)}
    (he : IsHomotopyProduct fun s => (e s).map (constFunctor (𝟙_ SSet.{u}) C)) :
    IsHomotopyProduct e := by
  have hc : IsIso (constFunctor (𝟙_ SSet.{u}) C) := by
    refine ⟨⟨(λ_ _).inv ≫ (ihom.ev _).app C, ?_, ?_⟩⟩
    · simp only [constFunctor, ← Category.assoc, leftUnitor_inv_naturality]
      rw [Category.assoc, MonoidalClosed.whiskerLeft_curry_ihom_ev_app, ← leftUnitor_hom,
        Iso.inv_hom_id]
    · apply MonoidalClosed.uncurry_injective
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
        MonoidalClosed.uncurry_id_eq_ev, whiskerLeft_snd, ← leftUnitor_hom, Iso.hom_inv_id_assoc]
  let Φ := (hoFunctor.map (constFunctor (𝟙_ SSet.{u}) C)).toFunctor
  let ff : Φ.FullyFaithful :=
    (Cat.equivOfIso (asIso (hoFunctor.map (constFunctor _ C)))).fullyFaithfulFunctor
  intro w
  refine ⟨fun v v' hv => ff.map_injective ((he ((constFunctor _ C).app _ w)).1 (funext fun s =>
    (Φ.map_comp v _).symm.trans ((congrArg Φ.map (congrFun hv s)).trans (Φ.map_comp v' _)))),
    fun m => ?_⟩
  obtain ⟨u, hu⟩ := (he ((constFunctor _ C).app _ w)).2 fun s => Φ.map (m s)
  obtain ⟨v, rfl⟩ := (ff.homEquiv (X := HomotopyCategory.mk (V := (truncation 2).obj C) w)
    (Y := HomotopyCategory.mk x)).surjective u
  exact ⟨v, funext fun s => ff.map_injective ((Φ.map_comp _ _).trans (congrFun hu s))⟩

variable [Quasicategory C]

/-- A cone on a discrete diagram whose edges form a product in the homotopy category is a limit in
the homotopy category. -/
theorem isHomotopyLimit_of_isHomotopyProduct (h₀ : ι₀ ≫ h = SSet.const x) (h₁ : ι₁ ≫ h = hom a)
    {e : ∀ s, Edge x (a s)} (he : ∀ s, (component h h₀ h₁ s).edge = (e s).edge)
    (hprod : IsHomotopyProduct e) : IsHomotopyLimit h x where
  exists_prism {b} c c₀ c₁ := by
    rw [h₁] at c₁
    obtain ⟨v, hv⟩ := (hprod b).2 fun s => HomotopyCategory.homMk (edgeAt c s (a := b) (b := a s)
      (by rw [c₀, SSet.const_app_vertex]) (by rw [c₁]; exact hom_app_zero a s)).toTruncated
    obtain ⟨u, rfl⟩ := TwoCells.exists_homMk_eq v
    obtain ⟨d, d₀, d₁, hd⟩ := MapEdge.exists_cls_eq (constCls (sset S) u ≫ cls h h₀ h₁)
    refine ⟨u, (MapEdge.cls_comp_cls_iff _ _ _ _ _ h₀ h₁ c₀ c₁).1 (hd.symm.trans ?_)⟩
    refine cls_eq_of_forall d₀ d₁ c₀ c₁ fun s => ?_
    exact homMk_eq_of_edge_eq (SSet.const_app_vertex _ _) (hom_app_zero a s) rfl rfl
      ((homMk_edgeAt_of_constCls_comp he u d₀ d₁ hd.symm s).trans (congrFun hv s))
  homMk_eq {b} e₁ e₂ σ₁ σ₂ h₂ h₂' hσ hσ' hf := by
    obtain ⟨c₀, c₁⟩ := ι_comp_face_one h₂ hσ
    rw [h₁] at c₁
    refine (hprod b).1 (funext fun s => ?_)
    exact (homMk_edgeAt_of_constCls_comp he e₁ c₀ c₁
      ((MapEdge.cls_comp_cls_iff _ _ _ _ _ h₀ h₁ c₀ c₁).2 ⟨σ₁, h₂, hσ, rfl⟩) s).symm.trans
        (homMk_edgeAt_of_constCls_comp he e₂ c₀ c₁
          ((MapEdge.cls_comp_cls_iff _ _ _ _ _ h₀ h₁ c₀ c₁).2 ⟨σ₂, h₂', hσ', hf.symm⟩) s)

/-- **A cone on a discrete diagram is a limit cone exactly when its edges become products in the
homotopy categories of all functor quasicategories.** -/
theorem isFinalCone_iff_forall_isHomotopyProduct (h₀ : ι₀ ≫ h = SSet.const x)
    (h₁ : ι₁ ≫ h = hom a) {e : ∀ s, Edge x (a s)}
    (he : ∀ s, (component h h₀ h₁ s).edge = (e s).edge) :
    IsFinalCone h x ↔
      ∀ K : SSet.{u}, IsHomotopyProduct fun s => (e s).map (constFunctor K C) := by
  have H₀ : ∀ K : SSet.{u}, ι₀ ≫ h ≫ constFunctor K C = SSet.const ((constFunctor K C).app _ x) :=
    fun K => by rw [reassoc_of% h₀, const_comp]
  have H₁ : ∀ K : SSet.{u}, ι₁ ≫ h ≫ constFunctor K C =
      hom fun s => (constFunctor K C).app _ (a s) := fun K => by
    rw [reassoc_of% h₁, discreteHom_comp]
  have He : ∀ (K : SSet.{u}) s, (component _ (H₀ K) (H₁ K) s).edge =
      ((e s).map (constFunctor K C)).edge := fun K s =>
    congrArg ((constFunctor K C).app _) (he s)
  refine ⟨fun hh K => isHomotopyProduct_of_isFinalCone (He K) (isFinalCone_of_evalAt fun k => ?_),
    fun hh => isFinalCone_of_isHomotopyLimit h₀ (isHomotopyLimit_of_isHomotopyProduct h₀ h₁ he
      (isHomotopyProduct_of_map_constFunctor (hh _))) fun K =>
        isHomotopyLimit_of_isHomotopyProduct (H₀ K) (H₁ K) (He K) (hh K)⟩
  have e : constFunctor K C ≫ SSet.evalAt C k = 𝟙 C := by
    rw [comp_evalAt, MonoidalClosed.uncurry_curry, lift_snd]
  rw [Category.assoc, e, Category.comp_id]
  exact (congrArg (fun φ : C ⟶ C => φ.app (op ⦋0⦌) x) e).symm ▸ hh

end Discrete

section ProductCone

variable {C Y : SSet.{u}} {ι : Type}

/-- Product cones are the cones that become products in the homotopy categories of all functor
quasicategories. -/
theorem isProductCone_iff_bijective {F : Discrete ι ⥤ hoFunctor.obj C} (c : Cone F) :
    IsProductCone c ↔ ∀ (K : SSet.{u}) (z : hoFunctor.obj ((ihom K).obj C)),
      Function.Bijective fun (f : z ⟶ (hoFunctor.map (constFunctor K C)).toFunctor.obj c.pt)
        (i : ι) => f ≫ (hoFunctor.map (constFunctor K C)).toFunctor.map (c.π.app ⟨i⟩) :=
  forall_congr' fun _ => nonempty_isLimit_iff_bijective _

/-- The cone over a discrete diagram in the homotopy category that a family of edges gives. -/
abbrev edgeFan {x : C _⦋0⦌} {a : ι → C _⦋0⦌} (e : ∀ i, Edge x (a i)) :
    Fan fun i => (HomotopyCategory.mk (a i) : hoFunctor.obj C) :=
  Fan.mk (HomotopyCategory.mk x : hoFunctor.obj C) fun i => HomotopyCategory.homMk (e i).toTruncated

/-- The image of the cone given by edges is given by their images. -/
theorem isProductCone_mapCone_edgeFan_iff {x : C _⦋0⦌} {a : ι → C _⦋0⦌} (e : ∀ i, Edge x (a i))
    (G : C ⟶ Y) : IsProductCone ((hoFunctor.map G).toFunctor.mapCone (edgeFan e)) ↔
      IsProductCone (edgeFan fun i => (e i).map G) :=
  (isProductCone_iff_bijective _).trans
    (isProductCone_iff_bijective (edgeFan fun i => (e i).map G)).symm

/-- Edges give a product cone when they become products in all functor quasicategories. -/
theorem isProductCone_edgeFan_iff_forall {x : C _⦋0⦌} {a : ι → C _⦋0⦌} (e : ∀ i, Edge x (a i)) :
    IsProductCone (edgeFan e) ↔ ∀ K : SSet.{u}, IsHomotopyProduct fun s : ULift.{u} ι =>
      (e s.down).map (constFunctor K C) := by
  refine (isProductCone_iff_bijective _).trans (forall_congr' fun K => ?_)
  have key : ∀ w : ((ihom K).obj C) _⦋0⦌, _ ↔ _ := fun w =>
    EquivLike.comp_bijective (fun (v : HomotopyCategory.mk
      (V := (truncation 2).obj ((ihom K).obj C)) w ⟶
        HomotopyCategory.mk ((constFunctor K C).app _ x)) (s : ULift.{u} ι) =>
          v ≫ HomotopyCategory.homMk ((e s.down).map (constFunctor K C)).toTruncated)
      (Equiv.piCongrLeft' _ Equiv.ulift)
  refine ⟨fun H w => (key w).1 (H (HomotopyCategory.mk w)), fun H z => ?_⟩
  obtain ⟨w, rfl⟩ := HomotopyCategory.mk_surjective z
  exact (key w).2 (H w)

variable [Quasicategory C] [Quasicategory Y]

/-- **Product cones are limit cones** on discrete diagrams. -/
theorem isProductCone_edgeFan_iff_isFinalCone {x : C _⦋0⦌} {a : ι → C _⦋0⦌}
    {e : ∀ i, Edge x (a i)} {h : sset (ULift.{u} ι) ⊗ Δ[1] ⟶ C} (h₀ : ι₀ ≫ h = SSet.const x)
    (h₁ : ι₁ ≫ h = hom fun s => a s.down)
    (he : ∀ s, (component h h₀ h₁ s).edge = (e s.down).edge) :
    IsProductCone (edgeFan e) ↔ IsFinalCone h x :=
  (isProductCone_edgeFan_iff_forall e).trans
    (isFinalCone_iff_forall_isHomotopyProduct h₀ h₁ (e := fun s => e s.down) he).symm

/-- Every cone over a discrete diagram in the homotopy category is given by a family of edges. -/
theorem cone_induction {motive : ∀ {F : Discrete ι ⥤ hoFunctor.obj C}, Cone F → Prop}
    (h : ∀ {x : C _⦋0⦌} {a : ι → C _⦋0⦌} (e : ∀ i, Edge x (a i)), motive (edgeFan e))
    {F : Discrete ι ⥤ hoFunctor.obj C} (c : Cone F) : motive c := by
  choose a ha using fun i => HomotopyCategory.mk_surjective (F.obj ⟨i⟩)
  obtain rfl : F = Discrete.functor fun i => (HomotopyCategory.mk (a i) : hoFunctor.obj C) :=
    Discrete.functor_ext fun i => (ha i).symm
  obtain ⟨pt, π⟩ := c
  obtain ⟨x, rfl⟩ := HomotopyCategory.mk_surjective pt
  choose e he using fun i => TwoCells.exists_homMk_eq (π.app ⟨i⟩)
  obtain rfl : (edgeFan e).π = π := by
    ext i
    exact he i.as
  exact h e

/-- **A functor that preserves limits of finite discrete diagrams preserves product cones.** -/
theorem preservesProductCones_of_isFinalCone {F : C ⟶ Y}
    (hF : ∀ (S : Type u) [Finite S] (h : sset S ⊗ Δ[1] ⟶ C) (x : C _⦋0⦌),
      ι₀ ≫ h = SSet.const x → IsFinalCone h x → IsFinalCone (h ≫ F) (F.app _ x)) :
    PreservesProductCones F := by
  intro ι _ D c
  refine cone_induction (motive := fun c => IsProductCone c →
    IsProductCone ((hoFunctor.map F).toFunctor.mapCone c)) (fun {x a} e hc => ?_) c
  obtain ⟨k, k₀, k₁, hk⟩ := exists_cone fun s : ULift.{u} ι => e s.down
  exact (isProductCone_mapCone_edgeFan_iff e F).2 ((isProductCone_edgeFan_iff_isFinalCone
    (h := k ≫ F) (e := fun i => (e i).map F) (by rw [reassoc_of% k₀, const_comp])
      (by rw [reassoc_of% k₁, discreteHom_comp]) fun s => congrArg (F.app _) (hk s)).2
        (hF _ k _ k₀ ((isProductCone_edgeFan_iff_isFinalCone k₀ k₁ hk).1 hc)))

/-- Functors that preserve finite products preserve limit cones on finite discrete diagrams. -/
theorem isFinalCone_comp_of_preservesFiniteProducts {F : C ⟶ Y}
    (hF : SSet.PreservesFiniteProducts F) {S : Type u} [Finite S] {h : sset S ⊗ Δ[1] ⟶ C}
    {x : C _⦋0⦌} (h₀ : ι₀ ≫ h = SSet.const x) (hh : IsFinalCone h x) :
    IsFinalCone (h ≫ F) (F.app _ x) := by
  have : Quasicategory C.op := JoyalHorn.quasicategory_op
  have : Quasicategory Y.op := JoyalHorn.quasicategory_op
  have : (sset S).op.HasDimensionLT 1 := inferInstanceAs ((sset S).HasDimensionLT 1)
  have : (sset S).op.Finite := finite_of_hasDimensionLT _ 1 fun i _ => Subtype.finite (α := S)
  rw [isFinalCone_iff_opCylinder h₀] at hh
  rw [isFinalCone_iff_opCylinder (by rw [reassoc_of% h₀, const_comp]), Functor.map_comp,
    ← Category.assoc]
  obtain ⟨c, hc, hx⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ _) _ _ rfl hh.1
  have e := (mapsToColimit_iff_isColimitCocone (opFunctor.map F) c).1
    (hF (sset S).op _ c (IsColimitCocone.sset (by rw [hc, hx]; exact hh)))
  rwa [hc, hx] at e

/-- **Functors that preserve finite products preserve product cones.** -/
theorem preservesProductCones_of_preservesFiniteProducts {F : C ⟶ Y}
    (hF : SSet.PreservesFiniteProducts F) : PreservesProductCones F :=
  preservesProductCones_of_isFinalCone fun _ _ _ _ => isFinalCone_comp_of_preservesFiniteProducts hF

end ProductCone

end ComplementaryLemmas

end
