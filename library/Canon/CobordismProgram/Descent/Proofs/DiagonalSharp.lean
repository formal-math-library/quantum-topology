import Canon.CobordismProgram.Descent.Proofs.SimplexTrivialisation
import Canon.CobordismProgram.Descent.Proofs.UniversalDiagonal

/-!
# The diagonal of a cartesian fibration of bisimplicial sets is sharp

Let `p : E ⟶ B` be a degreewise Kan fibration of bisimplicial sets whose structure maps are weak
homotopy equivalences on fibres. Over a simplex of the diagonal of `B` a trivialisation in the top
degree gives a degreewise universal equivalence from a product with the bisimplicial simplex, made
injective by a contractible factor. Its diagonal is a universal equivalence, so the base change of
the diagonal of `p` to the simplex is a product up to weak homotopy equivalence.

## Main results

* `CobordismProgram.Descent.isSharp_diag_map`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
  HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen
open SSet (baseChange.complex baseChange.map)

namespace CobordismProgram.Descent

open HigherCat Bisimplicial

variable {E B : SimplexCategoryᵒᵖ ⥤ SSet.{u}} (p : E ⟶ B)

/-- The map of fibres given by a structure map. -/
def fibreMap {a a' : SimplexCategoryᵒᵖ} (θ : a ⟶ a') {b : Δ[0] ⟶ B.obj a}
    {b' : Δ[0] ⟶ B.obj a'} (h : b ≫ B.map θ = b') :
    (baseChange.complex b (p.app a) : SSet.{u}) ⟶ baseChange.complex b' (p.app a') :=
  SSet.Subcomplex.lift ((baseChange.complex b (p.app a)).ι ≫ E.map θ ▷ Δ[0]) (by
    rintro l - ⟨⟨⟨e, t⟩, he⟩, rfl⟩
    subst h
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (p.naturality θ) l) e).trans
      (congrArg ((B.map θ).app l) (show (p.app a).app l e = b.app l t from he)))

section

variable {n : ℕ}

/-- The bisimplicial simplex, degree by degree. -/
noncomputable def simplexSquare (n : ℕ) : SimplexCategoryᵒᵖ ⥤ SSet.{u} :=
  ((Δ[n] : SSet.{u}) ⋙ Functor.const SimplexCategoryᵒᵖ) ⋙ tensorRight (Δ[n] : SSet.{u})

variable (x : Δ[n] ⟶ B.obj (op ⦋n⦌))

/-- The map of the bisimplicial simplex given by a simplex of top degree. -/
def squareMap : simplexSquare n ⟶ B where
  app a :=
    { app := fun l ↦ ↾fun z ↦
        (B.map (SSet.stdSimplex.objEquiv z.1).op).app l (x.app l z.2)
      naturality := fun l l' f ↦ ConcreteCategory.hom_ext _ _ fun z ↦ by
        refine Eq.trans ?_ (NatTrans.naturality_apply (B.map (SSet.stdSimplex.objEquiv z.1).op) f
          (x.app l z.2))
        exact congrArg _ (NatTrans.naturality_apply x f z.2) }
  naturality a a' f := by
    ext l z
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (B.map_comp (SSet.stdSimplex.objEquiv z.1).op f) l) (x.app l z.2)

/-- The base change of a map of bisimplicial sets to the bisimplicial simplex. -/
noncomputable def overSquare : SimplexCategoryᵒᵖ ⥤ SSet.{u} where
  obj a := baseChange.complex ((squareMap x).app a) (p.app a)
  map {a a'} f := SSet.Subcomplex.lift
    ((baseChange.complex ((squareMap x).app a) (p.app a)).ι ≫ (E.map f ⊗ₘ (simplexSquare n).map f))
    (by
      rintro l - ⟨⟨⟨e, z⟩, he⟩, rfl⟩
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app (p.naturality f) l) e).trans ?_
      refine (congrArg ((B.map f).app l)
        (show (p.app a).app l e = ((squareMap x).app a).app l z from he)).trans ?_
      exact (ConcreteCategory.congr_hom
        (NatTrans.congr_app ((squareMap x).naturality f) l) z).symm)
  map_id a := by
    ext l ⟨⟨e, z⟩, he⟩
    refine Subtype.ext (Prod.ext ?_ ?_)
    · change (E.map (𝟙 a)).app l e = e
      rw [E.map_id]
      rfl
    · change ((simplexSquare n).map (𝟙 a)).app l z = z
      rw [(simplexSquare n).map_id]
      rfl
  map_comp f g := by
    ext l ⟨⟨e, z⟩, he⟩
    refine Subtype.ext (Prod.ext ?_ ?_)
    · change (E.map (f ≫ g)).app l e = (E.map g).app l ((E.map f).app l e)
      rw [E.map_comp]
      rfl
    · change ((simplexSquare n).map (f ≫ g)).app l z =
        ((simplexSquare n).map g).app l (((simplexSquare n).map f).app l z)
      rw [(simplexSquare n).map_comp]
      rfl

variable {p x} {T : SSet.{u}}
  (l : T ⊗ Δ[n] ⟶ (baseChange.complex x (p.app (op ⦋n⦌)) : SSet.{u}))
  (hl : l ≫ toBase x (p.app (op ⦋n⦌)) = snd T Δ[n])

/-- The product with the bisimplicial simplex mapped to the base change by a trivialisation in the
top degree. -/
noncomputable def trivialisationMap (a : SimplexCategoryᵒᵖ) :
    T ⊗ (simplexSquare n).obj a ⟶
      (baseChange.complex ((squareMap x).app a) (p.app a) : SSet.{u}) :=
  let e : T ⊗ (simplexSquare n).obj a ⟶ E.obj a :=
    { app := fun m ↦ ↾fun z : T.obj m × (Δ[n] : SSet.{u}).obj a × (Δ[n] : SSet.{u}).obj m ↦
        (E.map (SSet.stdSimplex.objEquiv z.2.1).op).app m (l.app m (z.1, z.2.2)).1.1
      naturality := fun m m' f ↦ ConcreteCategory.hom_ext _ _
        fun (⟨t, θ, η⟩ : T.obj m × (Δ[n] : SSet.{u}).obj a × (Δ[n] : SSet.{u}).obj m) ↦ by
        refine Eq.trans ?_ (NatTrans.naturality_apply
          (E.map (SSet.stdSimplex.objEquiv θ).op) f
          (l.app m ((t, η) : T.obj m × (Δ[n] : SSet.{u}).obj m)).1.1)
        exact congrArg
          (fun w : (baseChange.complex x (p.app (op ⦋n⦌)) : SSet.{u}).obj m' ↦
            (E.map (SSet.stdSimplex.objEquiv θ).op).app m' w.1.1)
          (NatTrans.naturality_apply l f ((t, η) : T.obj m × (Δ[n] : SSet.{u}).obj m)) }
  SSet.Subcomplex.lift (lift e (snd _ _)) (by
    rintro m - ⟨⟨t, θ, η⟩, rfl⟩
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (p.naturality (SSet.stdSimplex.objEquiv θ).op) m) _).trans ?_
    refine congrArg ((B.map _).app m)
      ((l.app m ((t, η) : T.obj m × (Δ[n] : SSet.{u}).obj m)).2.trans ?_)
    let z : (T ⊗ Δ[n] : SSet.{u}).obj m := (t, η)
    have h : (toBase x (p.app (op ⦋n⦌))).app m (l.app m z) = η :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hl m) z
    exact congrArg (x.app m) h)

/-- The trivialisation commutes with the structure maps. -/
theorem trivialisationMap_naturality {a a' : SimplexCategoryᵒᵖ} (f : a ⟶ a') :
    T ◁ (simplexSquare n).map f ≫ trivialisationMap l hl a' =
      trivialisationMap l hl a ≫ (overSquare p x).map f := by
  ext m ⟨t, θ, η⟩
  refine Subtype.ext (Prod.ext ?_ rfl)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (E.map_comp (SSet.stdSimplex.objEquiv θ).op f) m) _

/-- In each degree the trivialisation is a universal equivalence. -/
theorem isUniversal_trivialisationMap [∀ a, Fibration (p.app a)]
    (hp : ∀ {a a' : SimplexCategoryᵒᵖ} (θ : a ⟶ a') (b : Δ[0] ⟶ B.obj a),
      IsWeakEquivalence (fibreMap p θ (rfl : b ≫ B.map θ = _)))
    (hl' : IsUniversal l (toBase x (p.app (op ⦋n⦌)))) (a : SimplexCategoryᵒᵖ) :
    IsUniversal (trivialisationMap l hl a) (toBase ((squareMap x).app a) (p.app a)) := by
  have hY : IsSharp (toBase ((squareMap x).app a) (p.app a)) :=
    (isSharp_of_fibration (p.app a)).toBase _
  refine isUniversal_of_fibrewise
    (show IsSharp (trivialisationMap l hl a ≫ toBase _ _) from isSharp_snd T _) hY fun b ↦ ?_
  let θ : (Δ[n] : SSet.{u}).obj a :=
    (b.app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 _))).1
  let g : op ⦋n⦌ ⟶ a := (SSet.stdSimplex.objEquiv θ).op
  let η : Δ[0] ⟶ (Δ[n] : SSet.{u}) := b ≫ snd _ _
  have hθ : ∀ m (s : (Δ[0] : SSet.{u}).obj m), (b.app m s).1 = θ := fun m s ↦ by
    have hs : s = (Δ[0] : SSet.{u}).map (SimplexCategory.isTerminalZero.from m.unop).op
        (SSet.stdSimplex.objEquiv.symm (𝟙 _)) :=
      SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)
    rw [hs, NatTrans.naturality_apply b]
    rfl
  have hb : (η ≫ x) ≫ B.map g = b ≫ (squareMap x).app a := by
    ext m s
    change (B.map g).app m (x.app m (b.app m s).2) = (B.map _).app m (x.app m (b.app m s).2)
    exact congrArg (fun k : (Δ[n] : SSet.{u}).obj a ↦
      (B.map (SSet.stdSimplex.objEquiv k).op).app m (x.app m (b.app m s).2)) (hθ m s).symm
  let u : (baseChange.complex b (trivialisationMap l hl a ≫ toBase _ _) : SSet.{u}) ⟶
      (baseChange.complex η (snd T Δ[n]) : SSet.{u}) :=
    SSet.Subcomplex.lift
      ((baseChange.complex b _).ι ≫ (T ◁ snd _ _) ▷ Δ[0]) (by
        rintro m - ⟨z, rfl⟩
        exact congrArg (fun w : ((simplexSquare n).obj a).obj m ↦ w.2) z.2)
  have hu : IsWeakEquivalence u := isWeakEquivalence_of_bijective _ fun m ↦ by
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨⟨t, w⟩, s⟩, hz⟩ ⟨⟨⟨t', w'⟩, s'⟩, hz'⟩ e
      obtain ⟨e₁, rfl⟩ := Prod.mk.inj (congrArg Subtype.val e)
      obtain ⟨rfl, -⟩ := Prod.mk.inj e₁
      change w = b.app m s at hz
      change w' = b.app m s at hz'
      subst hz hz'
      rfl
    · rintro ⟨⟨⟨t, w⟩, s⟩, hz⟩
      change w = η.app m s at hz
      subst hz
      exact ⟨⟨((t, b.app m s), s), rfl⟩, rfl⟩
  refine (isWeakEquivalence_of_bijective _ (compMap_bijective _ b (p.app a))).of_comp_right ?_
  have e : baseChange.map b (π := trivialisationMap l hl a ≫ toBase _ _) (π' := toBase _ _)
      (trivialisationMap l hl a) rfl ≫ compMap ((squareMap x).app a) b (p.app a) =
      u ≫ baseChange.map η l hl ≫ compMap x η (p.app (op ⦋n⦌)) ≫ fibreMap p g hb := by
    refine (cancel_mono (baseChange.complex _ _).ι).1 ?_
    ext m ⟨⟨⟨t, w⟩, s⟩, hz⟩
    · change w = b.app m s at hz
      subst hz
      change (E.map (SSet.stdSimplex.objEquiv (b.app m s).1).op).app m _ = (E.map g).app m _
      rw [hθ]
      rfl
  rw [e]
  refine hu.comp ((hl'.isWeakEquivalence_map hl η).comp
    ((isWeakEquivalence_of_bijective _ (compMap_bijective x η _)).comp ?_))
  clear e
  generalize b ≫ (squareMap x).app a = b' at hb
  subst hb
  exact hp g (η ≫ x)

end

/-- **The diagonal of a cartesian fibration is sharp**: if `p` is a Kan fibration in each degree
and the structure maps are weak homotopy equivalences on fibres, fibres of the diagonal of `p`
include into base changes to simplices by weak homotopy equivalences. -/
theorem isSharp_diag_map [∀ a, Fibration (p.app a)]
    (hp : ∀ {a a' : SimplexCategoryᵒᵖ} (θ : a ⟶ a') (b : Δ[0] ⟶ B.obj a),
      IsWeakEquivalence (fibreMap p θ (rfl : b ≫ B.map θ = _))) :
    IsSharp (diag.map p) := fun n σ v ↦ by
  let x : Δ[n] ⟶ B.obj (op ⦋n⦌) :=
    SSet.yonedaEquiv.symm
      (show (B.obj (op ⦋n⦌)).obj (op ⦋n⦌) from SSet.yonedaEquiv (X := diag.obj B) σ)
  have := fibration_of_isPullback (isPullback x (p.app (op ⦋n⦌)))
  obtain ⟨l, hl, hl'⟩ := exists_trivialisation (toBase x (p.app (op ⦋n⦌))) v
  generalize (baseChange.complex v (toBase x (p.app (op ⦋n⦌))) : SSet.{u}) = T at l hl hl'
  let Src : SimplexCategoryᵒᵖ ⥤ SSet.{u} := simplexSquare n ⋙ tensorLeft T
  let Z : SimplexCategoryᵒᵖ ⥤ SSet.{u} := overSquare p x ⋙ tensorRight (cofree T)
  let α : Src ⟶ Z :=
    { app := fun a ↦ lift (trivialisationMap l hl a) (fst _ _ ≫ toCofree T)
      naturality := fun a a' f ↦ by
        apply CartesianMonoidalCategory.hom_ext
        · exact trivialisationMap_naturality l hl f
        · rfl }
  let π : Z ⟶ simplexSquare n :=
    { app := fun a ↦ fst _ _ ≫ toBase ((squareMap x).app a) (p.app a)
      naturality := fun _ _ _ ↦ rfl }
  have : ∀ a, Mono (α.app a) := fun a ↦ by
    have : ∀ m, Mono ((α.app a).app m) := fun m ↦ (mono_iff_injective _).2 fun y y' e ↦ by
      have e₁ := congrArg (fun w ↦ w.1.1.2) e
      exact Prod.ext (toCofree_injective T m (congrArg (fun w ↦ w.2) e)) e₁
    exact NatTrans.mono_of_mono_app _
  have hproj : ∀ (Y : SSet.{u}) {D : SSet.{u}} (q : Y ⟶ D),
      IsUniversal (fst Y (cofree T)) q := fun Y D q A a ↦ by
    let c : (baseChange.complex a (fst Y (cofree T) ≫ q) : SSet.{u}) ⟶
        (baseChange.complex a q : SSet.{u}) ⊗ cofree T :=
      lift (baseChange.map a (fst _ _) rfl) (toSource _ _ ≫ snd _ _)
    have hc : IsWeakEquivalence c := isWeakEquivalence_of_bijective _ fun m ↦
      ⟨fun ⟨⟨⟨y, w⟩, t⟩, hy⟩ ⟨⟨⟨y', w'⟩, t'⟩, hy'⟩ e ↦ by
        obtain ⟨e₁, rfl⟩ := Prod.mk.inj (show ((_, w) : _ × _) = (_, w') from e)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (congrArg Subtype.val e₁)
        rfl, fun ⟨⟨⟨y, t⟩, hy⟩, w⟩ ↦ ⟨⟨((y, w), t), hy⟩, rfl⟩⟩
    exact show IsWeakEquivalence (c ≫ fst _ _) from hc.comp (isWeakEquivalence_fst_cofree T _)
  have hα : ∀ a, IsUniversal (α.app a) (π.app a) := fun a ↦
    (hproj _ (toBase ((squareMap x).app a) (p.app a))).of_comp_right
      (isUniversal_trivialisationMap l hl hp hl' a)
  have hdiag := isUniversal_diag_map α π hα
  -- the diagonal of the square receives the simplex
  let δ : Δ[n] ⟶ diag.obj (simplexSquare n) :=
    { app := fun m ↦ ↾fun y ↦ (y, y)
      naturality := fun _ _ _ ↦ rfl }
  have hσ : ∀ m (y : (Δ[n] : SSet.{u}).obj m),
      (B.map (SSet.stdSimplex.objEquiv y).op).app m (x.app m y) = σ.app m y := fun m y ↦ by
    have hy : y = (Δ[n] : SSet.{u}).map (SSet.stdSimplex.objEquiv y).op
        (SSet.stdSimplex.objEquiv.symm (𝟙 _)) :=
      SSet.stdSimplex.objEquiv.injective (Category.comp_id _).symm
    conv_rhs => rw [hy, NatTrans.naturality_apply σ]
    exact (NatTrans.naturality_apply (B.map (SSet.stdSimplex.objEquiv y).op)
      (SSet.stdSimplex.objEquiv y).op (SSet.yonedaEquiv σ))
  let q : diag.obj Z ⟶ diag.obj E := diag.map
    { app := fun a ↦ fst _ _ ≫ toSource ((squareMap x).app a) (p.app a)
      naturality := fun _ _ _ ↦ rfl }
  let κ : diag.obj Z ⟶ cofree T :=
    { app := fun m ↦ ↾fun z : ((overSquare p x).obj m).obj m × (cofree T).obj m ↦ z.2
      naturality := fun _ _ _ ↦ rfl }
  let u : ∀ {A : SSet.{u}} (a : A ⟶ Δ[n]),
      T ⊗ A ⟶ (baseChange.complex (a ≫ δ) (diag.map α ≫ diag.map π) : SSet.{u}) := fun {A} a ↦
    SSet.Subcomplex.lift (lift (X := diag.obj Src)
      { app := fun m ↦ ↾fun z : T.obj m × A.obj m ↦
          ((z.1, a.app m z.2, a.app m z.2) :
            T.obj m × (Δ[n] : SSet.{u}).obj m × (Δ[n] : SSet.{u}).obj m)
        naturality := fun m m' f ↦ by
          ext ⟨t, y⟩
          exact Prod.ext rfl (congrArg (fun y : (Δ[n] : SSet.{u}).obj m' ↦ (y, y))
            (NatTrans.naturality_apply a f y)) }
      (snd _ _)) (by
      rintro m - ⟨z, rfl⟩
      rfl)
  let c : ∀ {A : SSet.{u}} (a : A ⟶ Δ[n]) (a' : A ⟶ diag.obj B) (_ : a ≫ σ = a'),
      (baseChange.complex (a ≫ δ) (diag.map π) : SSet.{u}) ⟶
        (baseChange.complex a' (diag.map p) : SSet.{u}) ⊗ cofree T := fun {A} a a' h ↦
    lift (SSet.Subcomplex.lift (lift (toSource _ _ ≫ q) (toBase _ _)) (by
        rintro m - ⟨⟨⟨⟨⟨⟨e, w⟩, he⟩, k⟩, s⟩, hs⟩, rfl⟩
        subst h
        change w = (a.app m s, a.app m s) at hs
        subst hs
        exact he.trans (hσ m _)))
      (toSource _ _ ≫ κ)
  let Ψ : ∀ {A : SSet.{u}} (a : A ⟶ Δ[n]) (a' : A ⟶ diag.obj B) (_ : a ≫ σ = a'),
      T ⊗ A ⟶ (baseChange.complex a' (diag.map p) : SSet.{u}) := fun {A} a a' h ↦
    u a ≫ baseChange.map (a ≫ δ) (diag.map α) rfl ≫ c a a' h ≫ fst _ _
  have hΨ : ∀ {A : SSet.{u}} (a : A ⟶ Δ[n]) (a' : A ⟶ diag.obj B) (h : a ≫ σ = a'),
      IsWeakEquivalence (Ψ a a' h) := fun {A} a a' h ↦ by
    have hu : IsWeakEquivalence (u a) := isWeakEquivalence_of_bijective _ fun m ↦ by
      refine ⟨?_, fun ⟨⟨⟨t, w⟩, s⟩, hw⟩ ↦ ⟨(t, s), ?_⟩⟩
      · rintro ⟨t, y⟩ ⟨t', y'⟩ e
        obtain ⟨e₁, rfl⟩ := Prod.mk.inj (congrArg Subtype.val e)
        obtain ⟨rfl, -⟩ := Prod.mk.inj e₁
        rfl
      · change w = (a.app m s, a.app m s) at hw
        subst hw
        rfl
    have hc : IsWeakEquivalence (c a a' h) := isWeakEquivalence_of_bijective _ fun m ↦ by
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨⟨⟨⟨e, w⟩, he⟩, k⟩, s⟩, hs⟩ ⟨⟨⟨⟨⟨e', w'⟩, he'⟩, k'⟩, s'⟩, hs'⟩ hz
        obtain ⟨hz₁, rfl⟩ := Prod.mk.inj hz
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (congrArg Subtype.val hz₁)
        change w = (a ≫ δ).app m s at hs
        change w' = (a ≫ δ).app m s at hs'
        subst hs hs'
        rfl
      · rintro ⟨⟨⟨e, s⟩, he⟩, k⟩
        subst h
        exact ⟨⟨((⟨(e, (a.app m s, a.app m s)), he.trans (hσ m _).symm⟩, k), s), rfl⟩, rfl⟩
    exact hu.comp ((hdiag.isWeakEquivalence_map rfl (a ≫ δ)).comp
      (hc.comp (isWeakEquivalence_fst_cofree T _)))
  refine (hΨ v (v ≫ σ) rfl).of_comp_left ?_
  rw [show Ψ v (v ≫ σ) rfl ≫ reindex v rfl (diag.map p) =
    T ◁ v ≫ Ψ (𝟙 _) σ (Category.id_comp σ) from rfl]
  exact ((isWeakEquivalence_of_homotopyInverse v _ (vertex_homotopyInverse v).1
    (vertex_homotopyInverse v).2).tensor_left T).comp (hΨ _ _ (Category.id_comp σ))

end CobordismProgram.Descent
