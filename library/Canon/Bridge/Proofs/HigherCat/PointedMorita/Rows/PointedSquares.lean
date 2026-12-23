/-
Homotopy pullback squares of fibres of the images of the pointed row at `(0, …, 0)`.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.PointedRows
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.SquarePoints

/-!
# Squares of fibres of the pointed images

Let the rows present a complete `S` and let further rows consist of their pointed objects.  Then
the fibres of the images of the pointed row at `(0, …, 0)` satisfy the Segal conditions that those
of the rows satisfy: they form a full part of the pointed objects over the images, and an object
over two composable shapes lies in it as soon as its two restrictions do.

## Main results

* `HigherCat.Bridge.isHomotopyPullback_coreMap_imageFibre_segal_pointed`
* `HigherCat.Bridge.isHomotopyPullback_coreMap_imageFibre_degeneracy_pointed`
-/

universe u

open CategoryTheory Simplicial Opposite Limits InfinityCat
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace HigherCat.Bridge

/-- The component of the image of a vertex of the core. -/
theorem π₀_mk_coreMap_app {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y] (f : X ⟶ Y)
    (x : (SSet.core X : SSet.{u}) _⦋0⦌) :
    SSet.π₀.mk ((SSet.coreMap f).app _ x) = coreClass (f.app _ x.1) :=
  rfl

/-- The image of a vertex of the core under a composite. -/
theorem coreMap_app_comp {X Y Z : SSet.{u}} [Quasicategory X] [Quasicategory Z] (f : X ⟶ Y)
    (g : Y ⟶ Z) (x : (SSet.core X : SSet.{u}) _⦋0⦌) :
    SSet.π₀.mk ((SSet.coreMap g).app _ ((SSet.coreMap f).app _ x)) =
      coreClass ((f ≫ g).app _ x.1) :=
  rfl

/-- Equivalent maps into a simplicial set have equivalent values at every vertex. -/
theorem coreClass_evalAt_eq {A B C K : SSet.{u}} [Quasicategory A] [Quasicategory B]
    [Quasicategory C] {f : A ⟶ C} {g : B ⟶ C} (v : K _⦋0⦌)
    {r : (SSet.core ((ihom K).obj A) : SSet.{u}) _⦋0⦌}
    {z : (SSet.core ((ihom K).obj B) : SSet.{u}) _⦋0⦌}
    (h : SSet.π₀.mk ((SSet.coreMap ((ihom K).map f)).app _ r) =
      SSet.π₀.mk ((SSet.coreMap ((ihom K).map g)).app _ z)) :
    coreClass (f.app _ ((evalAt v A).app _ r.1)) =
      coreClass (g.app _ ((evalAt v B).app _ z.1)) := by
  have hn := congrArg (SSet.mapπ₀ (SSet.coreMap (evalAt v C))) h
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, coreMap_app_comp, coreMap_app_comp, evalAt_naturality,
    evalAt_naturality] at hn
  rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply] at hn
  exact hn

variable {m : ℕ} {𝒱 𝒱' : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}} {π' : 𝒱' ⟶ (Functor.const _).obj NFin.{u}}
  {U : 𝒱' ⟶ 𝒱} {S : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + m)}
  (hU : ∀ l, IsPointedObjects (π.app l) (π'.app l) (U.app l))

/-- Every object over the row at `(0, …, 0)` itself is an image. -/
theorem exists_toOverFibre_zero_eq (k : ℕ)
    (e : (overFibre π U k (zeroIndex m) : SSet.{u}) _⦋0⦌) :
    ∃ a, (toOverFibre hU k (zeroIndex m)).app _ a = e :=
  isFullImage_toOverFibre hU k (zeroIndex m) e fun v => by
    have h : e.1.1 ∈ imageObjects 𝒱' (op (zeroIndex m)) := ⟨e.1.1, by
      rw [show toZero (zeroIndex m) = 𝟙 _ from hom_zeroIndex_ext _ _, op_id,
        CategoryTheory.Functor.map_id]
      rfl⟩
    refine ⟨⟨⟨e.1.1, (vertex_mem_fullSubcomplex_iff _).2 h⟩, ?_⟩, ?_⟩
    · exact (congrArg (fun φ => φ.app _ (⟨e.1.1, (vertex_mem_fullSubcomplex_iff _).2 h⟩ :
        (imageRow 𝒱').obj (op (zeroIndex m)) _⦋0⦌) ∈
          (Subcomplex.ofSimplex (NFin.pt.{u} k)).obj _) (imageToOver_proj hU _)).mp e.2
    · exact ((congrArg (fun g => (overFibre π U k (zeroIndex m) : SSet.{u}).map g e)
        (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ (𝟙 _)))).trans
          ((overFibre π U k (zeroIndex m) : SSet.{u}).map_id_apply _ e)).symm

/-- Every object of the images comes from one of the row at `(0, …, 0)`. -/
theorem exists_imageFibreMap_toZero_eq (k : ℕ) (l : Fin m → SimplexCategory)
    (a : (imageFibre π' k l : SSet.{u}) _⦋0⦌) :
    ∃ a₀, (imageFibreMap π' k (toZero l)).app _ a₀ = a := by
  obtain ⟨x, hx⟩ := (vertex_mem_fullSubcomplex_iff _).1 a.1.2
  have hx' : x ∈ (InfinityCat.fullSubcomplex _ (imageObjects 𝒱' (op (zeroIndex m)))).obj
      (op ⦋0⦌) := (vertex_mem_fullSubcomplex_iff _).2 ⟨x, by
    rw [show toZero (zeroIndex m) = 𝟙 _ from hom_zeroIndex_ext _ _, op_id,
      CategoryTheory.Functor.map_id]
    rfl⟩
  refine ⟨⟨⟨x, hx'⟩, ?_⟩, Subtype.ext (Subtype.ext hx)⟩
  refine (congrArg (fun φ => φ.app (op ⦋0⦌) (⟨x, hx'⟩ :
    (imageRow 𝒱').obj (op (zeroIndex m)) _⦋0⦌) ∈
      (Subcomplex.ofSimplex (NFin.pt.{u} k)).obj _) (imageRow_map_proj π' (toZero l))).mp ?_
  exact (congrArg (fun y => ((imageRowProj π').app (op l)).app (op ⦋0⦌) y ∈
    (Subcomplex.ofSimplex (NFin.pt.{u} k)).obj _) (Subtype.ext hx)).mpr a.2

include hU in
/-- The pointed objects over images satisfy the squares that the images satisfy. -/
theorem isHomotopyPullback_overFibre (h : IsRowPresentation π S) (k : ℕ)
    {lW lX lY lZ : Fin m → SimplexCategory} {φ₁ : lX ⟶ lW} {φ₂ : lY ⟶ lW} {ψ₁ : lZ ⟶ lX}
    {ψ₂ : lZ ⟶ lY} (e : ψ₁ ≫ φ₁ = ψ₂ ≫ φ₂)
    (h₀ : ∀ n : ℕ, IsHomotopyPullback
      (InfinityCat.coreMap ((ihom (Δ[n] : SSet.{u})).map (imageFibreMap π k φ₁)))
      (InfinityCat.coreMap ((ihom (Δ[n] : SSet.{u})).map (imageFibreMap π k φ₂)))
      (InfinityCat.coreMap ((ihom (Δ[n] : SSet.{u})).map (imageFibreMap π k ψ₁)))
      (InfinityCat.coreMap ((ihom (Δ[n] : SSet.{u})).map (imageFibreMap π k ψ₂)))) (n : ℕ) :
    IsHomotopyPullback
      (SSet.coreMap ((ihom (Δ[n] : SSet.{u})).map (overFibreMap π U k φ₁)))
      (SSet.coreMap ((ihom (Δ[n] : SSet.{u})).map (overFibreMap π U k φ₂)))
      (SSet.coreMap ((ihom (Δ[n] : SSet.{u})).map (overFibreMap π U k ψ₁)))
      (SSet.coreMap ((ihom (Δ[n] : SSet.{u})).map (overFibreMap π U k ψ₂))) := by
  obtain ⟨z, hz, hz'⟩ := exists_overFibre_initial h hU k
  have := fun l => quasicategory_imageFibre h.1 k l
  have := fun l => quasicategory_overFibre hU h.1 k l
  have hF := fun l => isCoCartesianFibration_overFibreForget hU k l
  have w₀ : imageFibreMap π k φ₁ ≫ imageFibreMap π k ψ₁ =
      imageFibreMap π k φ₂ ≫ imageFibreMap π k ψ₂ := by
    refine (fibreOverMap_comp _ _ _ _ _).trans (Eq.trans ?_ (fibreOverMap_comp _ _ _ _ _).symm)
    congr 1
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, ← op_comp,
      ← op_comp, e]
  have w : overFibreMap π U k φ₁ ≫ overFibreMap π U k ψ₁ =
      overFibreMap π U k φ₂ ≫ overFibreMap π U k ψ₂ := by
    rw [overFibreMap_comp, overFibreMap_comp, e]
  refine (isHomotopyPullback_coreMap_iff_sset (by
    rw [← CategoryTheory.Functor.map_comp, w, CategoryTheory.Functor.map_comp])).1 ?_
  exact isHomotopyPullback_coreMap_ihom_of_leftFibration (hF lW) (hF lX) (hF lY) (hF lZ) (hz lW)
    (hz lX) (hz lY) (hz lZ) (overFibreMap_forget k φ₁) (overFibreMap_forget k φ₂)
    (overFibreMap_forget k ψ₁) (overFibreMap_forget k ψ₂) w w₀ (hz' φ₁) (hz' φ₂) (hz' ψ₁)
    (hz' ψ₂) h₀ n

include hU in
/-- The degeneracy from the row at `(0, …, 0)` is a homotopy monomorphism on the pointed objects
over images. -/
theorem isHomotopyPullback_overFibre_degeneracy (hS : IsSymmetricMonoidalComplete S)
    (h : IsRowPresentation π S) (k n : ℕ) (l : Fin m → SimplexCategory) :
    IsHomotopyPullback (𝟙 _) (𝟙 _)
      (SSet.coreMap ((ihom (Δ[n] : SSet.{u})).map (overFibreMap π U k (toZero l))))
      (SSet.coreMap ((ihom (Δ[n] : SSet.{u})).map (overFibreMap π U k (toZero l)))) := by
  have hid : ∀ {A : SSet.{u}} {pA : A ⟶ NFin.{u}} (s : A ⟶ A) (hs : s ≫ pA = pA),
      s = 𝟙 A → fibreOverMap s hs (NFin.pt k) = 𝟙 _ := fun s hs e => by
    subst e
    exact (cancel_mono (fibre _ _).ι).1 (by rw [fibreOverMap_ι, Category.comp_id, Category.id_comp])
  have key := isHomotopyPullback_overFibre hU h k (φ₁ := 𝟙 (zeroIndex m))
    (φ₂ := 𝟙 (zeroIndex m)) (ψ₁ := toZero l) (ψ₂ := toZero l) rfl (fun n => ?_) n
  · rw [overFibreMap, hid _ _ (by rw [op_id, CategoryTheory.Functor.map_id]),
      CategoryTheory.Functor.map_id, SSet.coreMap_id] at key
    exact key
  · rw [imageFibreMap, hid _ _ (by rw [op_id, CategoryTheory.Functor.map_id])]
    exact isHomotopyPullback_coreMap_imageFibre_degeneracy hS h (NFin.pt k) n l

/-- In a square of shapes with a common degeneracy, an object over the top lies in the part of the
images, up to equivalence, as soon as its two restrictions do. -/
theorem exists_π₀_eq_toOverFibre (hS : IsSymmetricMonoidalComplete S)
    (h : IsRowPresentation π S) (k : ℕ) {j : ℕ} {lW lX lY lZ : Fin m → SimplexCategory}
    {φ₁ : lX ⟶ lW} {φ₂ : lY ⟶ lW} {ψ₁ : lZ ⟶ lX} {ψ₂ : lZ ⟶ lY} (e : ψ₁ ≫ φ₁ = ψ₂ ≫ φ₂)
    (hE : IsHomotopyPullback
      (SSet.coreMap ((ihom (Δ[0] : SSet.{u})).map (overFibreMap π U k φ₁)))
      (SSet.coreMap ((ihom (Δ[0] : SSet.{u})).map (overFibreMap π U k φ₂)))
      (SSet.coreMap ((ihom (Δ[0] : SSet.{u})).map (overFibreMap π U k ψ₁)))
      (SSet.coreMap ((ihom (Δ[0] : SSet.{u})).map (overFibreMap π U k ψ₂))))
    (z : (SSet.core ((ihom (Δ[j] : SSet.{u})).obj (overFibre π U k lW : SSet.{u})) :
      SSet.{u}) _⦋0⦌)
    (x : (SSet.core ((ihom (Δ[j] : SSet.{u})).obj (imageFibre π' k lX : SSet.{u})) :
      SSet.{u}) _⦋0⦌)
    (y : (SSet.core ((ihom (Δ[j] : SSet.{u})).obj (imageFibre π' k lY : SSet.{u})) :
      SSet.{u}) _⦋0⦌)
    (hx : SSet.π₀.mk ((SSet.coreMap ((ihom (Δ[j] : SSet.{u})).map
        (toOverFibre hU k lX))).app _ x) =
      SSet.π₀.mk ((SSet.coreMap ((ihom (Δ[j] : SSet.{u})).map
        (overFibreMap π U k φ₁))).app _ z))
    (hy : SSet.π₀.mk ((SSet.coreMap ((ihom (Δ[j] : SSet.{u})).map
        (toOverFibre hU k lY))).app _ y) =
      SSet.π₀.mk ((SSet.coreMap ((ihom (Δ[j] : SSet.{u})).map
        (overFibreMap π U k φ₂))).app _ z)) :
    ∃ z' : (SSet.core ((ihom (Δ[j] : SSet.{u})).obj (imageFibre π' k lW : SSet.{u})) :
        SSet.{u}) _⦋0⦌,
      SSet.π₀.mk ((SSet.coreMap ((ihom (Δ[j] : SSet.{u})).map
        (toOverFibre hU k lW))).app _ z') = SSet.π₀.mk z := by
  have := fun l => quasicategory_overFibre hU h.1 k l
  have := fun l => quasicategory_imageFibre (fun l => (hU l).1) (π := π') k l
  have := mono_toOverFibre hU k lW
  refine exists_π₀_eq_core_of_full _ (isFullImage_toOverFibre hU k lW) z fun v => ?_
  have hE₀ := isHomotopyPullback_coreMap_of_point
    (by rw [overFibreMap_comp, overFibreMap_comp, e]) hE
  let D := SSet.coreMap (overFibreMap π U k (toZero lW))
  have hD : ∀ {l : Fin m → SimplexCategory} (w : l ⟶ lW),
      D ≫ SSet.coreMap (overFibreMap π U k w) = SSet.coreMap (overFibreMap π U k (toZero l)) :=
    fun {l} w => by
      rw [← SSet.coreMap_comp, overFibreMap_comp, hom_zeroIndex_ext (w ≫ toZero lW) (toZero l)]
  have hdiag : IsHomotopyPullback (𝟙 _) (𝟙 _)
      (D ≫ SSet.coreMap (overFibreMap π U k φ₁) ≫ SSet.coreMap (overFibreMap π U k ψ₁))
      (D ≫ SSet.coreMap (overFibreMap π U k φ₁) ≫ SSet.coreMap (overFibreMap π U k ψ₁)) := by
    rw [← Category.assoc, hD, ← SSet.coreMap_comp, overFibreMap_comp,
      hom_zeroIndex_ext (ψ₁ ≫ toZero lX) (toZero lZ), ← SSet.coreMap_id]
    refine isHomotopyPullback_coreMap_of_point rfl ?_
    rw [CategoryTheory.Functor.map_id, SSet.coreMap_id]
    exact isHomotopyPullback_overFibre_degeneracy hU hS h k 0 lZ
  let ev : (SSet.core (overFibre π U k lW : SSet.{u}) : SSet.{u}) _⦋0⦌ :=
    ⟨(evalAt v _).app _ z.1, Canon.vertex_mem_core _⟩
  have hev : ∀ {l : Fin m → SimplexCategory} (φ : l ⟶ lW)
      (r : (SSet.core ((ihom (Δ[j] : SSet.{u})).obj (imageFibre π' k l : SSet.{u})) :
        SSet.{u}) _⦋0⦌),
      SSet.π₀.mk ((SSet.coreMap ((ihom (Δ[j] : SSet.{u})).map
          (toOverFibre hU k l))).app _ r) =
        SSet.π₀.mk ((SSet.coreMap ((ihom (Δ[j] : SSet.{u})).map
          (overFibreMap π U k φ))).app _ z) →
      ∃ r₀, SSet.π₀.mk ((D ≫ SSet.coreMap (overFibreMap π U k φ)).app _ r₀) =
        SSet.π₀.mk ((SSet.coreMap (overFibreMap π U k φ)).app _ ev) := by
    intro l φ r hr
    obtain ⟨a₀, ha₀⟩ := exists_imageFibreMap_toZero_eq k l ((evalAt v _).app _ r.1)
    refine ⟨⟨(toOverFibre hU k (zeroIndex m)).app _ a₀, Canon.vertex_mem_core _⟩, ?_⟩
    rw [hD]
    refine (π₀_mk_coreMap_app _ _).trans (Eq.trans ?_ (π₀_mk_coreMap_app _ ev).symm)
    refine Eq.trans (congrArg coreClass ?_) (coreClass_evalAt_eq v hr)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      (imageFibreMap_toOverFibre hU k (toZero l)) _) a₀).symm.trans
        (congrArg ((toOverFibre hU k l).app _) ha₀)
  obtain ⟨x₀, hx₀⟩ := hev φ₁ x hx
  obtain ⟨y₀, hy₀⟩ := hev φ₂ y hy
  obtain ⟨c, hc⟩ :=
    exists_image_of_isHomotopyPullback hE₀ D hdiag ev x₀ y₀ hx₀ hy₀
  obtain ⟨a₀, ha₀⟩ := exists_toOverFibre_zero_eq hU k c.1
  refine ⟨(imageFibreMap π' k (toZero lW)).app _ a₀, Eq.trans ?_ hc⟩
  refine congrArg SSet.π₀.mk (Subtype.ext ?_)
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    (imageFibreMap_toOverFibre hU k (toZero lW)) _) a₀).trans ?_
  exact congrArg ((overFibreMap π U k (toZero lW)).app _) ha₀

include hU in
/-- The images of the pointed row at `(0, …, 0)` are Segal in every entry of the multi-index, over
every pointed finite set. -/
theorem isHomotopyPullback_coreMap_imageFibre_segal_pointed (hS : IsSymmetricMonoidalComplete S)
    (h : IsRowPresentation π S) (c : NFin.{u} _⦋0⦌) (j : ℕ) (i : Fin m)
    (l : Fin m → SimplexCategory) (p q : ℕ) :
    let φ₁ := (sliceFunctor i l).map (SimplexCategory.subinterval (n := p + q) 0 p (by omega))
    let φ₂ := (sliceFunctor i l).map (SimplexCategory.subinterval (n := p + q) p q le_rfl)
    let ψ₁ := (sliceFunctor i l).map (SimplexCategory.const ⦋0⦌ ⦋p⦌ (Fin.last p))
    let ψ₂ := (sliceFunctor i l).map (SimplexCategory.const ⦋0⦌ ⦋q⦌ 0)
    IsHomotopyPullback
      (InfinityCat.coreMap ((ihom (Δ[j] : SSet.{u})).map
        (fibreOverMap ((imageRow 𝒱').map φ₁.op) (imageRow_map_proj π' φ₁) c)))
      (InfinityCat.coreMap ((ihom (Δ[j] : SSet.{u})).map
        (fibreOverMap ((imageRow 𝒱').map φ₂.op) (imageRow_map_proj π' φ₂) c)))
      (InfinityCat.coreMap ((ihom (Δ[j] : SSet.{u})).map
        (fibreOverMap ((imageRow 𝒱').map ψ₁.op) (imageRow_map_proj π' ψ₁) c)))
      (InfinityCat.coreMap ((ihom (Δ[j] : SSet.{u})).map
        (fibreOverMap ((imageRow 𝒱').map ψ₂.op) (imageRow_map_proj π' ψ₂) c))) := by
  intro φ₁ φ₂ ψ₁ ψ₂
  obtain ⟨k, rfl⟩ := exists_eq_pt c
  have e : ψ₁ ≫ φ₁ = ψ₂ ≫ φ₂ := by
    simp only [φ₁, φ₂, ψ₁, ψ₂, ← CategoryTheory.Functor.map_comp]
    refine congrArg _ (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => Fin.ext ?_)))
    simp [SimplexCategory.subinterval, SimplexCategory.const, SimplexCategory.comp_toOrderHom]
    exact (Nat.zero_add p).symm
  have := fun l => quasicategory_overFibre hU h.1 k l
  have := fun l => quasicategory_imageFibre (fun l => (hU l).1) (π := π') k l
  have := fun l => mono_toOverFibre hU k l
  have hw : imageFibreMap π' k φ₁ ≫ imageFibreMap π' k ψ₁ =
      imageFibreMap π' k φ₂ ≫ imageFibreMap π' k ψ₂ := by
    refine (fibreOverMap_comp _ _ _ _ _).trans (Eq.trans ?_ (fibreOverMap_comp _ _ _ _ _).symm)
    congr 1
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, ← op_comp,
      ← op_comp, e]
  have hE := fun n => isHomotopyPullback_overFibre hU h k e
    (fun n => isHomotopyPullback_coreMap_imageFibre_segal hS h (NFin.pt k) n i l p q) n
  have hn : ∀ {l₁ l₂ : Fin m → SimplexCategory} (w : l₁ ⟶ l₂),
      SSet.coreMap ((ihom (Δ[j] : SSet.{u})).map (imageFibreMap π' k w)) ≫
          SSet.coreMap ((ihom (Δ[j] : SSet.{u})).map (toOverFibre hU k l₁)) =
        SSet.coreMap ((ihom (Δ[j] : SSet.{u})).map (toOverFibre hU k l₂)) ≫
          SSet.coreMap ((ihom (Δ[j] : SSet.{u})).map (overFibreMap π U k w)) := fun w => by
    rw [← SSet.coreMap_comp, ← SSet.coreMap_comp, ← CategoryTheory.Functor.map_comp,
      ← CategoryTheory.Functor.map_comp, imageFibreMap_toOverFibre]
  have hη : ∀ l, IsHomotopyPullback (𝟙 _) (𝟙 _)
      (SSet.coreMap ((ihom (Δ[j] : SSet.{u})).map (toOverFibre hU k l)))
      (SSet.coreMap ((ihom (Δ[j] : SSet.{u})).map (toOverFibre hU k l))) := fun l =>
    isHomotopyPullback_diag_core_of_full _ (isFullImage_toOverFibre hU k l) _
  have w : (ihom (Δ[j] : SSet.{u})).map (imageFibreMap π' k φ₁) ≫
      (ihom (Δ[j] : SSet.{u})).map (imageFibreMap π' k ψ₁) =
      (ihom (Δ[j] : SSet.{u})).map (imageFibreMap π' k φ₂) ≫
      (ihom (Δ[j] : SSet.{u})).map (imageFibreMap π' k ψ₂) := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, hw]
  refine (isHomotopyPullback_coreMap_iff_sset w).2 ?_
  exact isHomotopyPullback_of_parts (hE j) (hn φ₁) (hn φ₂) (hn ψ₁) (hn ψ₂)
    (by rw [← SSet.coreMap_comp, ← SSet.coreMap_comp, w]) (hη _) (hη _) (hη _) (hη _)
    (exists_π₀_eq_toOverFibre hU hS h k e (hE 0))

include hU in
/-- The degeneracy from the row at `(0, …, 0)` is a homotopy monomorphism on the fibres of the
images of the pointed row at `(0, …, 0)`, over every pointed finite set. -/
theorem isHomotopyPullback_coreMap_imageFibre_degeneracy_pointed
    (hS : IsSymmetricMonoidalComplete S) (h : IsRowPresentation π S) (c : NFin.{u} _⦋0⦌) (j : ℕ)
    (l : Fin m → SimplexCategory) :
    let G := fibreOverMap ((imageRow 𝒱').map (toZero l).op) (imageRow_map_proj π' (toZero l)) c
    IsHomotopyPullback (InfinityCat.coreMap ((ihom (Δ[j] : SSet.{u})).map (𝟙 _)))
      (InfinityCat.coreMap ((ihom (Δ[j] : SSet.{u})).map (𝟙 _)))
      (InfinityCat.coreMap ((ihom (Δ[j] : SSet.{u})).map G))
      (InfinityCat.coreMap ((ihom (Δ[j] : SSet.{u})).map G)) := by
  intro G
  obtain ⟨k, rfl⟩ := exists_eq_pt c
  have := fun l => quasicategory_overFibre hU h.1 k l
  have := fun l => quasicategory_imageFibre (fun l => (hU l).1) (π := π') k l
  have := fun l => mono_toOverFibre hU k l
  have hη : ∀ l, IsHomotopyPullback (𝟙 _) (𝟙 _)
      (SSet.coreMap ((ihom (Δ[j] : SSet.{u})).map (toOverFibre hU k l)))
      (SSet.coreMap ((ihom (Δ[j] : SSet.{u})).map (toOverFibre hU k l))) := fun l =>
    isHomotopyPullback_diag_core_of_full _ (isFullImage_toOverFibre hU k l) _
  refine (isHomotopyPullback_coreMap_iff_sset rfl).2 ?_
  rw [CategoryTheory.Functor.map_id, SSet.coreMap_id]
  refine isHomotopyPullback_diag_of_comp (hη l) ?_
  rw [← SSet.coreMap_comp, ← CategoryTheory.Functor.map_comp, imageFibreMap_toOverFibre,
    CategoryTheory.Functor.map_comp, SSet.coreMap_comp]
  exact isHomotopyPullback_diag_comp (hη _)
    (isHomotopyPullback_overFibre_degeneracy hU hS h k j l)

end HigherCat.Bridge
