import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.CobordismProgram.Descent.Proofs.Sharp
import Canon.Lemmas.HigherCat.RowPresentationInvariance
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.CellsOverBase
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Gluing
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits

/-!
# Fibrewise weak homotopy equivalences of sharp maps

A map over a base between sharp maps which is a weak homotopy equivalence on every fibre is a
universal equivalence. It is first a weak homotopy equivalence over every face of every simplex,
hence by gluing over every union of faces, so that maps into Kan complexes extend simplex by
simplex of the base. A map which is not injective becomes injective after a product with a
contractible simplicial set.

## Main definitions

* `CobordismProgram.Descent.cofree`: the cofree simplicial set on a family of pointed sets.

## Main results

* `CobordismProgram.Descent.isUniversal_of_fibrewise`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open SSet (baseChange.complex baseChange.map)

namespace CobordismProgram.Descent

open HigherCat

variable {X Y B : SSet.{u}}

/-! ### Injective maps into contractible simplicial sets -/

/-- The simplicial set whose simplices choose, for every map of simplices into theirs, a simplex of
`X` or nothing. -/
def cofree (X : SSet.{u}) : SSet.{u} where
  obj l := ∀ (m : SimplexCategoryᵒᵖ), (l ⟶ m) → Option (X.obj m)
  map θ := ↾fun w m φ ↦ w m (θ ≫ φ)
  map_id _ := ConcreteCategory.hom_ext _ _ fun w ↦
    funext fun m ↦ funext fun φ ↦ congrArg (w m) (Category.id_comp φ)
  map_comp θ θ' := ConcreteCategory.hom_ext _ _ fun w ↦
    funext fun m ↦ funext fun φ ↦ congrArg (w m) (Category.assoc θ θ' φ)

/-- A simplicial set maps to its cofree one. -/
def toCofree (X : SSet.{u}) : X ⟶ cofree X where
  app _ := ↾fun x _ φ ↦ some (X.map φ x)
  naturality l l' θ := by
    ext x
    funext m φ
    exact congrArg some (X.map_comp_apply θ φ x).symm

/-- The map to the cofree simplicial set is injective. -/
theorem toCofree_injective (X : SSet.{u}) (l : SimplexCategoryᵒᵖ) :
    Function.Injective ((toCofree X).app l) := fun x y h ↦ by
  have := congrFun (congrFun h l) (𝟙 l)
  exact (X.map_id_apply l x).symm.trans
    ((Option.some_injective _ this).trans (X.map_id_apply l y))

/-- The cofree simplicial set lifts against every monomorphism. -/
theorem rlp_cofree (X : SSet.{u}) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      (SSet.stdSimplex.isTerminalObj₀.from (cofree X)) := by
  classical
  intro A A' i hi
  have : Mono i := hi
  have hinj : ∀ l, Function.Injective (i.app l) := fun l ↦ (mono_iff_injective _).1 inferInstance
  refine ⟨fun {a b} sq ↦ ?_⟩
  let v : ∀ (m : SimplexCategoryᵒᵖ), A'.obj m → Option (X.obj m) := fun m y ↦
    if h : ∃ x, i.app m x = y then a.app m h.choose m (𝟙 m) else none
  refine CommSq.HasLift.mk'
    { l :=
        { app := fun l ↦ ↾fun y m φ ↦ v m (A'.map φ y)
          naturality := fun l l' θ ↦ by
            ext y
            funext m φ
            exact congrArg (v m) (A'.map_comp_apply θ φ y).symm }
      fac_left := ?_
      fac_right := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ }
  ext l x
  funext m φ
  change v m (A'.map φ (i.app l x)) = a.app l x m φ
  have h : ∃ z, i.app m z = A'.map φ (i.app l x) :=
    ⟨A.map φ x, NatTrans.naturality_apply i φ x⟩
  have hz : h.choose = A.map φ x :=
    hinj m (h.choose_spec.trans (NatTrans.naturality_apply i φ x).symm)
  rw [show v m (A'.map φ (i.app l x)) = a.app m h.choose m (𝟙 m) from dif_pos h, hz,
    NatTrans.naturality_apply a φ x]
  exact congrArg (a.app l x m) (Category.comp_id φ)

/-- The cofree simplicial set is weakly contractible. -/
theorem isWeakEquivalence_cofree (X : SSet.{u}) :
    IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from (cofree X)) :=
  (Bridge.isWeakEquivalence_iff _).1 (Canon.IsWeakEquivalence.of_rlp (rlp_cofree X))

/-- The projection from a product with the cofree simplicial set is a weak homotopy equivalence. -/
theorem isWeakEquivalence_fst_cofree (X Y : SSet.{u}) :
    IsWeakEquivalence (fst Y (cofree X)) := by
  rw [show fst Y (cofree X) =
      Y ◁ SSet.stdSimplex.isTerminalObj₀.from (cofree X) ≫ fst Y Δ[0] from rfl]
  refine ((isWeakEquivalence_cofree X).tensor_left Y).comp
    (isWeakEquivalence_of_bijective _ fun l ↦ ⟨fun a b h ↦ ?_, fun y ↦
      ⟨(y, SSet.stdSimplex.objEquiv.symm (SimplexCategory.isTerminalZero.from _)), rfl⟩⟩)
  exact Prod.ext h (SSet.stdSimplex.objEquiv.injective
    (SimplexCategory.isTerminalZero.hom_ext _ _))

/-- A sharp map stays sharp after a product with a fixed simplicial set. -/
theorem IsSharp.fst_comp {q : X ⟶ B} (hq : IsSharp q) (W : SSet.{u}) :
    IsSharp (fst X W ≫ q) := fun n σ v ↦ by
  let c : ∀ {A : SSet.{u}} (a : A ⟶ B),
      (baseChange.complex a q : SSet.{u}) ⊗ W ⟶ baseChange.complex a (fst X W ≫ q) := fun a ↦
    SSet.Subcomplex.lift
      (lift (lift (fst _ _ ≫ toSource a q) (snd _ _)) (fst _ _ ≫ Descent.toBase a q)) (by
        rintro l - ⟨⟨z, w⟩, rfl⟩
        exact z.2)
  have hc : ∀ {A : SSet.{u}} (a : A ⟶ B), IsWeakEquivalence (c a) := fun a ↦
    isWeakEquivalence_of_bijective _ fun l ↦ ⟨fun z z' e ↦ by
      obtain ⟨⟨⟨x, t⟩, h⟩, w⟩ := z
      obtain ⟨⟨⟨x', t'⟩, h'⟩, w'⟩ := z'
      obtain ⟨e₁, rfl⟩ := Prod.mk.inj (congrArg Subtype.val e)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e₁
      rfl, fun ⟨⟨⟨x, w⟩, t⟩, h⟩ ↦ ⟨(⟨(x, t), h⟩, w), rfl⟩⟩
  refine (hc (v ≫ σ)).of_comp_left ?_
  rw [show c (v ≫ σ) ≫ reindex v rfl (fst X W ≫ q) = reindex v rfl q ▷ W ≫ c σ from rfl]
  exact ((hq σ v).tensor_right W).comp (hc σ)

/-! ### Fibrewise equivalences -/

variable {f : X ⟶ Y} {π : Y ⟶ B}

/-- A fibrewise equivalence of sharp maps is a weak homotopy equivalence over every simplex. -/
theorem isWeakEquivalence_map_of_fibrewise (hX : IsSharp (f ≫ π)) (hY : IsSharp π)
    (h : ∀ b : Δ[0] ⟶ B, IsWeakEquivalence (baseChange.map b (π := f ≫ π) (π' := π) f rfl))
    {n : ℕ} (σ : Δ[n] ⟶ B) :
    IsWeakEquivalence (baseChange.map σ (π := f ≫ π) (π' := π) f rfl) := by
  let v : Δ[0] ⟶ (Δ[n] : SSet.{u}) := SSet.yonedaEquiv.symm (SSet.stdSimplex.obj₀Equiv.symm 0)
  refine (hX σ v).of_comp_left ?_
  rw [show reindex v rfl (f ≫ π) ≫ baseChange.map σ f rfl =
      baseChange.map (v ≫ σ) f rfl ≫ reindex v rfl π from rfl]
  exact (h (v ≫ σ)).comp (hY σ v)

/-- A fibrewise equivalence of sharp maps is a weak homotopy equivalence over every union of faces
of every simplex. -/
theorem isWeakEquivalence_fromPreimage_faces (hX : IsSharp (f ≫ π)) (hY : IsSharp π)
    (h : ∀ b : Δ[0] ⟶ B, IsWeakEquivalence (baseChange.map b (π := f ≫ π) (π' := π) f rfl))
    {n : ℕ} (σ : Δ[n] ⟶ B) (S : Finset (Finset (Fin (n + 1)))) :
    IsWeakEquivalence (((S.sup SSet.stdSimplex.face).preimage (toBase σ π)).fromPreimage
      (baseChange.map σ (π := f ≫ π) (π' := π) f rfl)) := by
  classical
  let φ := baseChange.map σ (π := f ≫ π) (π' := π) f rfl
  have hbot : IsWeakEquivalence (((⊥ : (Δ[n] : SSet.{u}).Subcomplex).preimage
      (toBase σ π)).fromPreimage φ) :=
    isWeakEquivalence_of_bijective _ fun l ↦ ⟨fun x ↦ absurd x.2 id, fun x ↦ absurd x.2 id⟩
  have hface : ∀ F : Finset (Fin (n + 1)), IsWeakEquivalence
      (((SSet.stdSimplex.face F).preimage (toBase σ π)).fromPreimage φ) := fun F ↦ by
    rcases F.eq_empty_or_nonempty with rfl | hF
    · rw [SSet.stdSimplex.face_empty]
      exact hbot
    obtain ⟨m, hm⟩ : ∃ m, F.card = m + 1 := ⟨F.card - 1, by have := hF.card_pos; omega⟩
    let e := F.orderIsoOfFin hm
    let c : Δ[m] ⟶ (Δ[n] : SSet.{u}) :=
      SSet.stdSimplex.map (SimplexCategory.Hom.mk
        ((OrderHom.Subtype.val _).comp e.toOrderEmbedding.toOrderHom))
    have hc : SSet.stdSimplex.face F = SSet.Subcomplex.range c := by
      rw [SSet.Subcomplex.range_eq_ofSimplex, SSet.stdSimplex.face_eq_ofSimplex F m e]
      rfl
    have hinj : ∀ l, Function.Injective (c.app l) := fun l x y hxy ↦ by
      refine SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ ?_))
      funext i
      exact e.injective (Subtype.ext (congrArg (fun z ↦ SSet.stdSimplex.asOrderHom z i) hxy))
    rw [hc]
    let j : ∀ {W : SSet.{u}} (ρ : W ⟶ B), (baseChange.complex (c ≫ σ) ρ : SSet.{u}) ⟶
        ((SSet.Subcomplex.range c).preimage (toBase σ ρ) : SSet.{u}) := fun ρ ↦
      SSet.Subcomplex.lift (reindex c rfl ρ) (by
        rintro l - ⟨z, rfl⟩
        exact ⟨z.1.2, rfl⟩)
    have hj : ∀ {W : SSet.{u}} (ρ : W ⟶ B), IsWeakEquivalence (j ρ) := fun {W} ρ ↦ by
      refine isWeakEquivalence_of_bijective _ fun l ↦ ⟨?_, ?_⟩
      · rintro ⟨⟨x, t⟩, hx⟩ ⟨⟨x', t'⟩, hx'⟩ he
        obtain ⟨rfl, ht⟩ := Prod.mk.inj (congrArg (fun z ↦ z.1.1) he)
        obtain rfl := hinj l ht
        rfl
      · rintro ⟨⟨⟨x, t⟩, hx⟩, s, hs⟩
        change c.app l s = t at hs
        subst hs
        exact ⟨⟨(x, s), hx⟩, rfl⟩
    refine (hj (f ≫ π)).of_comp_left ?_
    exact show IsWeakEquivalence (baseChange.map (c ≫ σ) f rfl ≫ j π) from
      (isWeakEquivalence_map_of_fibrewise hX hY h (c ≫ σ)).comp (hj π)
  induction hS : S.card using Nat.strong_induction_on generalizing S with
  | _ k ih =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨F, hF⟩
    · exact hbot
    obtain ⟨T, hT, rfl⟩ : ∃ T, F ∉ T ∧ insert F T = S :=
      ⟨S.erase F, Finset.notMem_erase _ _, Finset.insert_erase hF⟩
    rw [Finset.card_insert_of_notMem hT] at hS
    rw [Finset.sup_insert]
    refine (Bridge.isWeakEquivalence_iff _).1 (Canon.IsWeakEquivalence.fromPreimage_sup
      (S := (SSet.stdSimplex.face F).preimage (toBase σ π))
      (T := (T.sup SSet.stdSimplex.face).preimage (toBase σ π))
      ((Bridge.isWeakEquivalence_iff _).2 (hface F))
      ((Bridge.isWeakEquivalence_iff _).2 (ih T.card (by omega) T rfl))
      ((Bridge.isWeakEquivalence_iff _).2 ?_))
    have e : SSet.stdSimplex.face.{u} F ⊓ T.sup SSet.stdSimplex.face =
        (T.image (F ⊓ ·)).sup SSet.stdSimplex.face := by
      rw [Finset.sup_image, Finset.sup_eq_iSup, Finset.sup_eq_iSup]
      ext l z
      have hG : ∀ G, SSet.stdSimplex.face.{u} (F ∩ G) =
          SSet.stdSimplex.face F ⊓ SSet.stdSimplex.face G :=
        fun G ↦ (SSet.stdSimplex.face_inter_face F G).symm
      simp [hG]
    rw [← SSet.Subcomplex.preimage_min, e]
    exact ih _ (Finset.card_image_le.trans_lt (by omega)) _ rfl

/-- An injective fibrewise equivalence of sharp maps is a weak homotopy equivalence. -/
theorem isWeakEquivalence_of_fibrewise_of_mono [Mono f] (hX : IsSharp (f ≫ π)) (hY : IsSharp π)
    (h : ∀ b : Δ[0] ⟶ B, IsWeakEquivalence (baseChange.map b (π := f ≫ π) (π' := π) f rfl)) :
    IsWeakEquivalence f := by
  rw [← SSet.Subcomplex.toRange_ι f]
  refine (isWeakEquivalence_of_isIso _).comp ((Bridge.isWeakEquivalence_iff _).1
    (Canon.IsWeakEquivalence.of_extension_unionProd fun Z V _ V' g ↦ ?_))
  refine SSet.exists_extension_of_overSimplex (fst _ _ ≫ π) g fun {n} t g' _ ↦ ?_
  let σ : Δ[n] ⟶ B := SSet.yonedaEquiv.symm t
  let φ := baseChange.map σ (π := f ≫ π) (π' := π) f rfl
  let P : (baseChange.complex σ π : SSet.{u}).Subcomplex :=
    (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).preimage (toBase σ π)
  let R : (baseChange.complex σ π : SSet.{u}).Subcomplex := SSet.Subcomplex.range φ
  have : Mono φ := by
    have : ∀ l, Mono (φ.app l) := fun l ↦ (mono_iff_injective _).2
      (map_injective σ f rfl l ((mono_iff_injective _).1 inferInstance))
    exact NatTrans.mono_of_mono_app φ
  have hR : IsWeakEquivalence R.ι := by
    refine (isWeakEquivalence_of_isIso (SSet.Subcomplex.toRange φ)).of_comp_left ?_
    rw [SSet.Subcomplex.toRange_ι]
    exact isWeakEquivalence_map_of_fibrewise hX hY h σ
  have hP : IsWeakEquivalence (P.fromPreimage φ) := by
    have hb : (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex) =
        (Finset.univ.image fun i : Fin (n + 1) ↦ ({i}ᶜ : Finset (Fin (n + 1)))).sup
          SSet.stdSimplex.face := by
      rw [Finset.sup_image, Finset.sup_univ_eq_iSup, SSet.boundary_eq_iSup]
      rfl
    dsimp only [P]
    rw [hb]
    exact isWeakEquivalence_fromPreimage_faces hX hY h σ _
  let α : (P.preimage φ : SSet.{u}) ⟶ (R ⊓ P : SSet.Subcomplex _) :=
    SSet.Subcomplex.lift ((P.preimage φ).ι ≫ φ) (by
      rintro l - ⟨z, rfl⟩
      exact ⟨⟨z.1, rfl⟩, z.2⟩)
  have hα : IsWeakEquivalence α := isWeakEquivalence_of_bijective _ fun l ↦ ⟨fun z z' e ↦
    Subtype.ext (map_injective σ f rfl l ((mono_iff_injective _).1 inferInstance)
      (congrArg Subtype.val e)), by
    rintro ⟨_, ⟨z, rfl⟩, hz⟩
    exact ⟨⟨z, hz⟩, rfl⟩⟩
  have hRP : IsWeakEquivalence (SSet.Subcomplex.homOfLE (inf_le_right : R ⊓ P ≤ P)) :=
    hα.of_comp_left hP
  have hU : IsWeakEquivalence (R ⊔ P).ι := by
    refine (isWeakEquivalence_inr_of_isPushout
      (SSet.Subcomplex.BicartSq.isPushout (A₁ := R ⊓ P) (A₂ := R) (A₃ := P) (A₄ := R ⊔ P)
        ⟨rfl, rfl⟩).flip hRP).of_comp_left ?_
    rw [SSet.Subcomplex.homOfLE_ι]
    exact hR
  let U := R ⊔ P
  let Ψ : (baseChange.complex σ π : SSet.{u}) ⊗ V ⟶
      (SSet.overSimplex (fst Y V ≫ π) t : SSet.{u}) :=
    SSet.Subcomplex.lift (lift (fst _ _ ≫ toBase σ π) (lift (fst _ _ ≫ toSource σ π) (snd _ _))) (by
      rintro l - ⟨⟨z, v⟩, rfl⟩
      exact z.2.symm)
  have hΨ : ∀ l (z : ((baseChange.complex σ π : SSet.{u}) ⊗ V).obj l),
      (Ψ.app l z).1 ∈ (SSet.overPart (fst Y V ≫ π)
        ((SSet.Subcomplex.range f).unionProd V') t).obj l ↔ z ∈ (U.unionProd V').obj l := by
    rintro l ⟨⟨⟨y, p⟩, hy⟩, v⟩
    constructor
    · rintro ⟨-, ⟨-, ⟨-, hv⟩ | ⟨⟨x, rfl⟩, -⟩⟩ | ⟨hp, -⟩⟩
      exacts [Or.inl ⟨trivial, hv⟩, Or.inr ⟨Or.inl ⟨⟨(x, p), hy⟩, rfl⟩, trivial⟩,
        Or.inr ⟨Or.inr hp, trivial⟩]
    · intro hz
      refine ⟨(Ψ.app l (⟨(y, p), hy⟩, v)).2, ?_⟩
      rcases hz with ⟨-, hv⟩ | ⟨⟨z, hz⟩ | hp, -⟩
      · exact Or.inl ⟨trivial, Or.inl ⟨trivial, hv⟩⟩
      · exact Or.inl ⟨trivial, Or.inr ⟨⟨z.1.1, congrArg (fun w ↦ w.1.1) hz⟩, trivial⟩⟩
      · exact Or.inr ⟨hp, trivial⟩
  have : IsIso Ψ := isIso_of_bijective Ψ fun l ↦ ⟨?_, ?_⟩
  · obtain ⟨G, hG⟩ := Canon.IsWeakEquivalence.exists_extension_unionProd
      ((Bridge.isWeakEquivalence_iff _).2 hU) V'
      (SSet.Subcomplex.lift ((U.unionProd V').ι ≫ Ψ ≫ SSet.Subcomplex.ι _) (by
        rintro l - ⟨z, rfl⟩
        exact (hΨ l z.1).2 z.2) ≫ g')
    refine ⟨inv Ψ ≫ G, ?_⟩
    ext l z
    obtain ⟨w, hw⟩ : ∃ w, Ψ.app l w = ⟨z.1, z.2.1⟩ :=
      ⟨(inv Ψ).app l ⟨z.1, z.2.1⟩,
        ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id Ψ) l) _⟩
    have hwU : w ∈ (U.unionProd V').obj l :=
      (hΨ l w).1 (by rw [hw]; exact z.2)
    change G.app l ((inv Ψ).app l ⟨z.1, z.2.1⟩) = g'.app l z
    rw [← hw, show (inv Ψ).app l (Ψ.app l w) = w from
      ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.hom_inv_id Ψ) l) w]
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hG l) ⟨w, hwU⟩).trans ?_
    exact congrArg (g'.app l) (Subtype.ext (congrArg Subtype.val hw :))
  · rintro ⟨⟨⟨y, p⟩, hy⟩, v⟩ ⟨⟨⟨y', p'⟩, hy'⟩, v'⟩ e
    obtain ⟨rfl, e'⟩ := Prod.mk.inj (congrArg Subtype.val e)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
    rfl
  · rintro ⟨⟨p, y, v⟩, hz⟩
    exact ⟨(⟨(y, p), hz.symm⟩, v), rfl⟩

/-- A fibrewise equivalence of sharp maps is a weak homotopy equivalence. -/
theorem isWeakEquivalence_of_fibrewise (hX : IsSharp (f ≫ π)) (hY : IsSharp π)
    (h : ∀ b : Δ[0] ⟶ B, IsWeakEquivalence (baseChange.map b (π := f ≫ π) (π' := π) f rfl)) :
    IsWeakEquivalence f := by
  let g : X ⟶ Y ⊗ cofree X := lift f (toCofree X)
  have : Mono g := by
    have : ∀ l, Mono (g.app l) := fun l ↦ (mono_iff_injective _).2 fun x y e ↦
      toCofree_injective X l (congrArg (fun z : (Y ⊗ cofree X).obj l ↦ z.2) e)
    exact NatTrans.mono_of_mono_app g
  have hg : IsWeakEquivalence g := by
    refine isWeakEquivalence_of_fibrewise_of_mono (π := fst _ _ ≫ π)
      (show IsSharp (f ≫ π) from hX) (hY.fst_comp _) fun b ↦ ?_
    have hp : IsWeakEquivalence (baseChange.map b (π := fst Y (cofree X) ≫ π) (π' := π)
        (fst _ _) rfl) := by
      let c : (baseChange.complex b (fst Y (cofree X) ≫ π) : SSet.{u}) ⟶
          (baseChange.complex b π : SSet.{u}) ⊗ cofree X :=
        lift (baseChange.map b (fst _ _) rfl) (toSource _ _ ≫ snd _ _)
      have hc : IsWeakEquivalence c := isWeakEquivalence_of_bijective _ fun l ↦
        ⟨fun ⟨⟨⟨y, w⟩, t⟩, hy⟩ ⟨⟨⟨y', w'⟩, t'⟩, hy'⟩ e ↦ by
          obtain ⟨e₁, rfl⟩ := Prod.mk.inj (show ((_, w) : _ × _) = (_, w') from e)
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (congrArg Subtype.val e₁)
          rfl, fun ⟨⟨⟨y, t⟩, hy⟩, w⟩ ↦ ⟨⟨((y, w), t), hy⟩, rfl⟩⟩
      exact show IsWeakEquivalence (c ≫ fst _ _) from hc.comp (isWeakEquivalence_fst_cofree X _)
    exact hp.of_comp_right (show IsWeakEquivalence (baseChange.map b g rfl ≫
      baseChange.map b (fst _ _) rfl) from h b)
  exact show IsWeakEquivalence (g ≫ fst _ _) from hg.comp (isWeakEquivalence_fst_cofree X _)

/-- A fibrewise equivalence of sharp maps is a universal equivalence. -/
theorem isUniversal_of_fibrewise (hX : IsSharp (f ≫ π)) (hY : IsSharp π)
    (h : ∀ b : Δ[0] ⟶ B, IsWeakEquivalence (baseChange.map b (π := f ≫ π) (π' := π) f rfl)) :
    IsUniversal f π := fun A a ↦ by
  refine isWeakEquivalence_of_fibrewise (π := toBase a π)
    (show IsSharp (toBase a (f ≫ π)) from hX.toBase a) (hY.toBase a) fun b ↦ ?_
  refine (isWeakEquivalence_of_bijective _ (compMap_bijective a b π)).of_comp_right ?_
  rw [show baseChange.map b (π := baseChange.map a f rfl ≫ toBase a π) (π' := toBase a π)
      (baseChange.map a (π := f ≫ π) (π' := π) f rfl) rfl ≫ compMap a b π =
      compMap a b (f ≫ π) ≫ baseChange.map (b ≫ a) f rfl from rfl]
  exact (isWeakEquivalence_of_bijective _ (compMap_bijective a b _)).comp (h _)

end CobordismProgram.Descent
