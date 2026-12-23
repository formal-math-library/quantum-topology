/-
Maps of cocones that are determined by a mono into the base.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Extension.PathCocone

/-!
# Cocones along refinements

* `DiskFunctor.SliceCocone.transfer`: a map between legs of two cocones, composed with a morphism.
* `DiskFunctor.SliceCocone.Refinement`: morphisms into the objects over the base after which the
  objects lie over a mono `g`, along which the maps of two cocones are determined.
* `DiskFunctor.SliceCocone.Refinement.existsUnique_extend`: with a refinement, every map of the
  cocones composed with `g` is that of exactly one map of the cocones.
-/

open CategoryTheory

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor.SliceCocone

universe vE uE v u

variable {C : Type*} [Category C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {hC : ContinuousComp C}
  {P : C → Prop} {F : DiskFunctor.{v, u} hC P} {M M' : C} {E : Type uE} [Category.{vE} E]
  {G G' : F.SliceCocone M E}

/-- A map between legs of two cocones, composed with a morphism. -/
def transfer {X D : {D : C // P D}} (r : X.1 ⟶ D.1) {e : D.1 ⟶ M} (φ : G.leg D e ⟶ G'.leg D e)
    {h : X.1 ⟶ M} (w : r ≫ e = h) : G.leg X h ⟶ G'.leg X h :=
  (G.cell r e h w).hom ≫ Functor.whiskerLeft ((F.map X D).obj ⟨r⟩) φ ≫ (G'.cell r e h w).inv

theorem transfer_app {X D : {D : C // P D}} (r : X.1 ⟶ D.1) {e : D.1 ⟶ M}
    (φ : G.leg D e ⟶ G'.leg D e) {h : X.1 ⟶ M} (w : r ≫ e = h) (x : F.obj X) :
    (transfer r φ w).app x = (G.cell r e h w).hom.app x ≫
      φ.app (((F.map X D).obj ⟨r⟩).obj x) ≫ (G'.cell r e h w).inv.app x :=
  rfl

theorem transfer_injective {X D : {D : C // P D}} {r : X.1 ⟶ D.1} {e : D.1 ⟶ M} {h : X.1 ⟶ M}
    (w : r ≫ e = h) (hr : Function.Injective fun φ : G.leg D e ⟶ G'.leg D e =>
      Functor.whiskerLeft ((F.map X D).obj ⟨r⟩) φ) :
    Function.Injective fun φ : G.leg D e ⟶ G'.leg D e => transfer r φ w := fun _ _ hφ =>
  hr ((cancel_mono (G'.cell r e h w).inv).1 ((cancel_epi (G.cell r e h w).hom).1 hφ))

theorem transfer_surjective {X D : {D : C // P D}} {r : X.1 ⟶ D.1} {e : D.1 ⟶ M} {h : X.1 ⟶ M}
    (w : r ≫ e = h) (hr : Function.Surjective fun φ : G.leg D e ⟶ G'.leg D e =>
      Functor.whiskerLeft ((F.map X D).obj ⟨r⟩) φ) :
    Function.Surjective fun φ : G.leg D e ⟶ G'.leg D e => transfer r φ w := fun ψ => by
  obtain ⟨φ, hφ⟩ := hr ((G.cell r e h w).inv ≫ ψ ≫ (G'.cell r e h w).hom)
  refine ⟨φ, ?_⟩
  dsimp only [transfer] at hφ ⊢
  rw [hφ]
  simp

/-- Composing with two morphisms in turn is composing with their composite. -/
theorem transfer_transfer {Y X D : {D : C // P D}} (q : Y.1 ⟶ X.1) (r : X.1 ⟶ D.1)
    (p : Y.1 ⟶ D.1) (hp : q ≫ r = p) {e : D.1 ⟶ M} (φ : G.leg D e ⟶ G'.leg D e) {h : X.1 ⟶ M}
    (w : r ≫ e = h) {g : Y.1 ⟶ M} (v : q ≫ h = g) (u₀ : p ≫ e = g) :
    transfer q (transfer r φ w) v = transfer p φ u₀ := by
  ext y
  simp only [transfer_app, Category.assoc]
  rw [G'.cell_comp_inv q r p e h g hp w v u₀ y, G.cell_comp_assoc q r p e h g hp w v u₀ y,
    φ.naturality_assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id_app]
  simp

/-- A map of cocones agrees with its composites. -/
theorem transfer_hom (m : G ⟶ G') {X D : {D : C // P D}} (r : X.1 ⟶ D.1) (e : D.1 ⟶ M)
    {h : X.1 ⟶ M} (w : r ≫ e = h) : transfer r (m.app D e) w = m.app X h := by
  rw [transfer, ← m.comm_assoc, Iso.hom_inv_id, Category.comp_id]

/-- Maps with all composites equal to the components form a map of cocones. -/
theorem comm_of_transfer (m : ∀ D f, G.leg D f ⟶ G'.leg D f) {D D' : {D : C // P D}}
    (a : D.1 ⟶ D'.1) (f' : D'.1 ⟶ M) (f : D.1 ⟶ M) (w : a ≫ f' = f)
    (h : transfer a (m D' f') w = m D f) : m D f ≫ (G'.cell a f' f w).hom =
      (G.cell a f' f w).hom ≫ Functor.whiskerLeft ((F.map D D').obj ⟨a⟩) (m D' f') := by
  rw [← h, transfer]
  simp

variable (G G') in
/-- At every object over the base a morphism after which it lies over `g`, such that the composite
with it is bijective on maps of legs, and such that any two of them have a common refinement. -/
structure Refinement (g : M' ⟶ M) where
  /-- The refined object. -/
  src : ∀ D : {D : C // P D}, (D.1 ⟶ M) → {D : C // P D}
  /-- The morphism to the object. -/
  map : ∀ D f, (src D f).1 ⟶ D.1
  /-- The map of the refined object. -/
  lift : ∀ D f, (src D f).1 ⟶ M'
  map_comp : ∀ D f, map D f ≫ f = lift D f ≫ g
  bijective : ∀ (D : {D : C // P D}) (f : D.1 ⟶ M), Function.Bijective fun φ : G.leg D f ⟶
    G'.leg D f => Functor.whiskerLeft ((F.map (src D f) D).obj ⟨map D f⟩) φ
  exists_common : ∀ {D D' : {D : C // P D}} (b : D.1 ⟶ D'.1) (f' : D'.1 ⟶ M) (f : D.1 ⟶ M),
    b ≫ f' = f → ∃ (Z : {D : C // P D}) (a : Z.1 ⟶ (src D f).1) (b' : Z.1 ⟶ (src D' f').1),
      b' ≫ map D' f' = a ≫ map D f ≫ b ∧ Function.Injective fun φ : G.leg D f ⟶ G'.leg D f =>
        Functor.whiskerLeft ((F.map Z D).obj ⟨a ≫ map D f⟩) φ

variable {g : M' ⟶ M} (R : Refinement G G' g)

include R in
/-- With a refinement every map of the composite cocones is that of exactly one map. -/
theorem Refinement.existsUnique_extend [Mono g]
    (u : PathCocone.precompCocone G g ⟶ PathCocone.precompCocone G' g) :
    ∃! m : G ⟶ G', ∀ D e, m.app D (e ≫ g) = u.app D e := by
  have hu : ∀ {X D : {D : C // P D}} (r : X.1 ⟶ D.1) (e : D.1 ⟶ M') (h : X.1 ⟶ M') (w : r ≫ e = h),
      transfer (G := G) (G' := G') r (u.app D e)
        ((Category.assoc r e g).symm.trans (congrArg (· ≫ g) w)) = u.app X h :=
    fun r e h w => transfer_hom u r e w
  choose m hm using fun D f =>
    transfer_surjective (R.map_comp D f) (R.bijective D f).2 (u.app (R.src D f) (R.lift D f))
  have hm₀ : ∀ D f, transfer (R.map D f) (m D f) (R.map_comp D f) =
      u.app (R.src D f) (R.lift D f) := hm
  have hcomm : ∀ {D D' : {D : C // P D}} (b : D.1 ⟶ D'.1) (f' : D'.1 ⟶ M) (f : D.1 ⟶ M)
      (w : b ≫ f' = f), transfer b (m D' f') w = m D f := fun {D D'} b f' f w => by
    obtain ⟨Z, a, b', hb, hinj⟩ := R.exists_common b f' f w
    have h₁ : (a ≫ R.map D f) ≫ f = (a ≫ R.lift D f) ≫ g := by
      rw [Category.assoc, Category.assoc, R.map_comp]
    have h₂ : b' ≫ R.lift D' f' = a ≫ R.lift D f := by
      rw [← cancel_mono g, Category.assoc, ← R.map_comp, ← Category.assoc, hb, ← h₁,
        Category.assoc, Category.assoc, Category.assoc, w]
    have h₃ : b' ≫ R.lift D' f' ≫ g = (a ≫ R.lift D f) ≫ g := by rw [← Category.assoc, h₂]
    refine transfer_injective h₁ hinj ?_
    change transfer (a ≫ R.map D f) _ h₁ = transfer (a ≫ R.map D f) _ h₁
    rw [transfer_transfer (a ≫ R.map D f) b (b' ≫ R.map D' f')
        (by rw [hb, Category.assoc]) (m D' f') w h₁
        ((Category.assoc _ _ _).trans ((congrArg (b' ≫ ·) (R.map_comp D' f')).trans h₃)),
      ← transfer_transfer b' (R.map D' f') _ rfl (m D' f') (R.map_comp D' f') h₃,
      ← transfer_transfer a (R.map D f) _ rfl (m D f) (R.map_comp D f)
        (Category.assoc _ _ _).symm, hm₀ D' f', hm₀ D f]
    exact (hu b' _ _ h₂).trans (hu a _ _ rfl).symm
  let n : G ⟶ G' :=
    ({ app := m, comm := fun a f' f w => comm_of_transfer m a f' f w (hcomm a f' f w) } : Hom G G')
  refine ⟨n, fun D e => ?_, fun m' hm' => hom_ext fun D f => ?_⟩
  · refine transfer_injective (R.map_comp D (e ≫ g)) (R.bijective D (e ≫ g)).1 ?_
    refine (hm₀ D (e ≫ g)).trans (hu _ _ _ ?_).symm
    rw [← cancel_mono g, Category.assoc, R.map_comp]
  · refine transfer_injective (R.map_comp D f) (R.bijective D f).1 ?_
    refine ((transfer_hom m' _ _ _).trans (hm' _ _)).trans (hm D f).symm

end FactorizationHomology.Bridge.DiskFunctor.SliceCocone

end
