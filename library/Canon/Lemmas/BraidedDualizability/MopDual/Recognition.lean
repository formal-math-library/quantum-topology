/-
A relative Deligne–Kelly tensor product recognised on generators by a section.
-/
import Canon.Lemmas.BraidedDualizability.Dense.Transformations
import Canon.Lemmas.TensorCat.Dual.BalancedDataConj
import Canon.PrTensor.Bimodule
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-!
# Recognition of relative Deligne–Kelly products on generators

Let `U : X ⥤ W`, `V : Y ⥤ M`, `V' : Y' ⥤ N` be dense generators, compatible with actions, and
let `Ξ` be a functor with a balancing on `Y × Y'` such that every such functor `Γ` is `Ξ`
followed by `Γ (y₀, S -)`.

* `BraidedDualizability.TensDual.balancedData_hom_ext`: balanced families of morphisms are
  then determined at the pairs `(y₀, S l)`.
* `BraidedDualizability.TensDual.balancedFunctor_hom_ext`: so are balanced transformations of
  cocontinuous balanced functors on `M × N`.
* `BraidedDualizability.TensDual.isRelativeDeligneKellyProduct_of_generators`: a cocontinuous
  balanced functor that restricts to `Ξ`, with `Ξ (y₀, S -)` the identity, is universal. No
  other relative product is used.
-/

universe u v₁ u₁ v₂ u₂ v₃ u₃

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

namespace BraidedDualizability.TensDual

/-- If every functor of two variables with a balancing is one fixed `Ξ` followed by its values
at the pairs `(y₀, S l)`, then two balanced families of morphisms between functors with a
balancing that agree at these pairs are equal: the two families are a functor with a
balancing in parallel pairs of morphisms. -/
theorem balancedData_hom_ext {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X]
    {Y : Type u₂} [Category.{v₂} Y] [MonoidalRightAction X Y] {Y' : Type u₃} [Category.{v₃} Y']
    [MonoidalLeftAction X Y'] {L : Type (u + 1)} [Category.{u} L]
    {Ξ : BalancedData X Y Y' L} {y₀ : Y} {S : L ⥤ Y'}
    (hΞ : ∀ (R : Type (u + 1)) [Category.{u} R] (Γ : BalancedData X Y Y' R),
      Nonempty (Γ.Iso (Ξ.postcomp (S ⋙ Γ.functor.obj y₀))))
    {R : Type (u + 1)} [Category.{u} R] {Φ Φ' : BalancedData X Y Y' R}
    (a b : Φ.functor ⟶ Φ'.functor)
    (ha : ∀ y x y', (Φ.balancing y x y').hom ≫ (a.app y).app (x ⊙ₗ y') =
      (a.app (y ⊙ᵣ x)).app y' ≫ (Φ'.balancing y x y').hom)
    (hb : ∀ y x y', (Φ.balancing y x y').hom ≫ (b.app y).app (x ⊙ₗ y') =
      (b.app (y ⊙ᵣ x)).app y' ≫ (Φ'.balancing y x y').hom)
    (h : ∀ l : L, (a.app y₀).app (S.obj l) = (b.app y₀).app (S.obj l)) : a = b := by
  let o : Y → Y' → (WalkingParallelPair ⥤ R) := fun y y' =>
    parallelPair ((a.app y).app y') ((b.app y).app y')
  let Γ : BalancedData X Y Y' (WalkingParallelPair ⥤ R) :=
    { functor :=
        { obj := fun y =>
            { obj := o y
              map := fun {y₁ y₂} g => parallelPairHom _ _ _ _ ((Φ.functor.obj y).map g)
                ((Φ'.functor.obj y).map g) ((a.app y).naturality g).symm
                ((b.app y).naturality g).symm
              map_id := fun _ => by ext (_ | _) <;> simp [o]
              map_comp := fun _ _ => by ext (_ | _) <;> simp [o] }
          map := fun {y₁ y₂} f =>
            { app := fun y' => parallelPairHom _ _ _ _ ((Φ.functor.map f).app y')
                ((Φ'.functor.map f).app y') (congrArg (fun t => t.app y') (a.naturality f)).symm
                (congrArg (fun t => t.app y') (b.naturality f)).symm
              naturality := fun _ _ g => by
                ext (_ | _)
                · exact (Φ.functor.map f).naturality g
                · exact (Φ'.functor.map f).naturality g }
          map_id := fun y => by ext y' (_ | _) <;> simp [o]
          map_comp := fun _ _ => by ext y' (_ | _) <;> simp [o] <;> rfl }
      balancing := fun y x y' => parallelPair.ext (Φ.balancing y x y') (Φ'.balancing y x y')
        (ha y x y').symm (hb y x y').symm
      balancing_naturality := fun f g t => by
        ext (_ | _)
        · exact Φ.balancing_naturality f g t
        · exact Φ'.balancing_naturality f g t
      pentagon := fun y x x' y' => by
        ext (_ | _)
        · exact Φ.pentagon y x x' y'
        · exact Φ'.pentagon y x x' y'
      triangle := fun y y' => by
        ext (_ | _)
        · exact Φ.triangle y y'
        · exact Φ'.triangle y y' }
  obtain ⟨e⟩ := hΞ _ Γ
  ext y y'
  have nl := (e.iso y y').hom.naturality WalkingParallelPairHom.left
  have nr := (e.iso y y').hom.naturality WalkingParallelPairHom.right
  change (a.app y).app y' ≫ _ = _ ≫ (a.app y₀).app _ at nl
  change (b.app y).app y' ≫ _ = _ ≫ (b.app y₀).app _ at nr
  rw [h, ← nr] at nl
  exact (cancel_mono ((e.iso y y').app WalkingParallelPair.one).hom).1 nl

variable {k : Type u} [Field k]
  {X : Type (u + 1)} [Category.{u} X] [MonoidalCategory X]
  {W : Type (u + 1)} [Category.{u} W] [MonoidalCategory W]
  {Y : Type (u + 1)} [Category.{u} Y] [MonoidalRightAction X Y]
  {Y' : Type (u + 1)} [Category.{u} Y'] [MonoidalLeftAction X Y']
  {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] [MonoidalRightAction W M]
  {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N] [MonoidalLeftAction W N]
  {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]
  {L' : Type (u + 1)} [Category.{u} L'] [Preadditive L'] [Linear k L']
  [IsLocallyPresentable.{u} L']
  {U : X ⥤ W} [U.Monoidal] {V : Y ⥤ M} {V' : Y' ⥤ N}

omit [Preadditive L] [Linear k L] in
/-- Balanced transformations between cocontinuous balanced functors on `M × N` are determined
at the pairs `(V y₀, V' (S l))`, when the generators are dense and every functor with a
balancing on them is `Ξ` followed by its values at the pairs `(y₀, S l)`. -/
theorem balancedFunctor_hom_ext (hV : IsCocontDense k V) (hV' : IsCocontDense k V')
    (r : RightLinearOver U V) (l : LeftLinearOver U V') {Ξ : BalancedData X Y Y' L} {y₀ : Y}
    {S : L ⥤ Y'}
    (hΞ : ∀ (R : Type (u + 1)) [Category.{u} R] (Γ : BalancedData X Y Y' R),
      Nonempty (Γ.Iso (Ξ.postcomp (S ⋙ Γ.functor.obj y₀))))
    {F F' : BalancedFunctor k W M N L'} (hF : IsCocontinuousBilinear k F.functor)
    (hF' : IsCocontinuousBilinear k F'.functor) (θ θ' : F ⟶ F')
    (h : ∀ p : L, (θ.natTrans.app (V.obj y₀)).app (V'.obj (S.obj p)) =
      (θ'.natTrans.app (V.obj y₀)).app (V'.obj (S.obj p))) : θ = θ' := by
  let R : (F ⟶ F') → ((F.restrictData r l).functor ⟶ (F'.restrictData r l).functor) := fun t =>
    Functor.whiskerLeft V (Functor.whiskerRight t.natTrans
      ((Functor.whiskeringLeft Y' N L').obj V'))
  have hR : ∀ (t : F ⟶ F') y x y', ((F.restrictData r l).balancing y x y').hom ≫
      ((R t).app y).app (x ⊙ₗ y') =
        ((R t).app (y ⊙ᵣ x)).app y' ≫ ((F'.restrictData r l).balancing y x y').hom := by
    intro t y x y'
    rw [BalancedFunctor.restrictData_balancing_hom, BalancedFunctor.restrictData_balancing_hom]
    change ((F.functor.map (r.iso y x).hom).app (V'.obj y') ≫ _ ≫
        (F.functor.obj (V.obj y)).map (l.iso x y').inv) ≫
        (t.natTrans.app (V.obj y)).app (V'.obj (x ⊙ₗ y')) =
      (t.natTrans.app (V.obj (y ⊙ᵣ x))).app (V'.obj y') ≫
        (F'.functor.map (r.iso y x).hom).app (V'.obj y') ≫ _ ≫
          (F'.functor.obj (V.obj y)).map (l.iso x y').inv
    have n₁ := congrArg (fun s => s.app (V'.obj y')) (t.natTrans.naturality (r.iso y x).hom)
    simp only [NatTrans.comp_app] at n₁
    rw [Category.assoc, Category.assoc, (t.natTrans.app (V.obj y)).naturality, ← reassoc_of% n₁,
      reassoc_of% (t.comm (V.obj y) (U.obj x) (V'.obj y'))]
  have hab : R θ = R θ' := balancedData_hom_ext hΞ (R θ) (R θ') (hR θ) (hR θ') h
  apply BalancedFunctor.Hom.ext
  exact hV.natTrans_ext₂ hV' hF hF' fun y y' => congrArg (fun s => (s.app y).app y') hab

/-- A cocontinuous balanced functor `B : M × N → L` exhibits `L` as a relative Deligne–Kelly
tensor product when it restricts on dense generators to a functor with a balancing `Ξ` such
that `Ξ (y₀, S -)` is the identity and every functor with a balancing on the generators is `Ξ`
followed by its values at `(y₀, S -)`. The hypothesis `hiso` says that isomorphisms of balanced
functors are found on the generators. -/
theorem isRelativeDeligneKellyProduct_of_generators (hL : IsLocallyPresentable.{u} L)
    (hV : IsCocontDense k V) (hV' : IsCocontDense k V') (r : RightLinearOver U V)
    (l : LeftLinearOver U V') (B : BalancedFunctor k W M N L)
    (hB : IsCocontinuousBilinear k B.functor) (Ξ : BalancedData X Y Y' L)
    (eB : (B.restrictData r l).Iso Ξ) (y₀ : Y) (S : L ⥤ Y')
    (hS : IsCocontinuousLinear k (S ⋙ V')) (e₁ : S ⋙ Ξ.functor.obj y₀ ≅ 𝟭 L)
    (hΞ : ∀ (R : Type (u + 1)) [Category.{u} R] (Γ : BalancedData X Y Y' R),
      Nonempty (Γ.Iso (Ξ.postcomp (S ⋙ Γ.functor.obj y₀))))
    (hiso : ∀ (L' : Type (u + 1)) [Category.{u} L'] [Preadditive L'] [Linear k L']
      [IsLocallyPresentable.{u} L'] (G₁ G₂ : BalancedFunctor k W M N L'),
      IsCocontinuousBilinear k G₁.functor → IsCocontinuousBilinear k G₂.functor →
        (G₁.restrictData r l).Iso (G₂.restrictData r l) → Nonempty (G₁ ≅ G₂)) :
    IsRelativeDeligneKellyProduct k B := by
  -- `ψ` identifies `p` with `B (V y₀, V' (S p))`
  let B₀ : L ⥤ L := (S ⋙ V') ⋙ B.functor.obj (V.obj y₀)
  let ψ : ∀ p, B₀.obj p ≅ p := fun p => eB.iso y₀ (S.obj p) ≪≫ e₁.app p
  have paste : ∀ {p₁ p₂ p₃ p₄ p₅ p₆ : L} {a : p₁ ⟶ p₂} {x' : p₂ ⟶ p₃} {x : p₁ ⟶ p₄}
      {m : p₄ ⟶ p₃} {y' : p₃ ⟶ p₅} {y : p₄ ⟶ p₆} {f : p₆ ⟶ p₅},
      a ≫ x' = x ≫ m → m ≫ y' = y ≫ f → a ≫ x' ≫ y' = (x ≫ y) ≫ f :=
    fun h₁ h₂ => by rw [reassoc_of% h₁, h₂, Category.assoc]
  have hψ : ∀ {p p' : L} (f : p ⟶ p'), B₀.map f ≫ (ψ p').hom = (ψ p).hom ≫ f :=
    fun {p p'} f => paste (eB.naturality_right y₀ (S.map f)) (e₁.hom.naturality f)
  refine ⟨hL, hB, fun L' _ _ _ _ => ?_⟩
  exact
    { faithful := ⟨fun {G G'} θ θ' h => by
        apply ObjectProperty.hom_ext
        ext p
        have h₀ : θ.hom.app (B₀.obj p) = θ'.hom.app (B₀.obj p) :=
          congrArg (fun t => (t.hom.natTrans.app (V.obj y₀)).app (V'.obj (S.obj p))) h
        rw [← cancel_epi (G.obj.map (ψ p).hom), θ.hom.naturality, θ'.hom.naturality, h₀]⟩
      full := ⟨fun {G G'} τ => by
        let σ : ∀ p, G.obj.obj (B₀.obj p) ⟶ G'.obj.obj (B₀.obj p) := fun p =>
          (τ.hom.natTrans.app (V.obj y₀)).app (V'.obj (S.obj p))
        have hσ : ∀ {p p' : L} (f : p ⟶ p'),
            G.obj.map (B₀.map f) ≫ σ p' = σ p ≫ G'.obj.map (B₀.map f) :=
          fun {p p'} f => (τ.hom.natTrans.app (V.obj y₀)).naturality (V'.map (S.map f))
        let η : G ⟶ G' := ObjectProperty.homMk
          { app := fun p => G.obj.map (ψ p).inv ≫ σ p ≫ G'.obj.map (ψ p).hom
            naturality := fun p p' f => by
              have e : f ≫ (ψ p').inv = (ψ p).inv ≫ B₀.map f := by
                rw [Iso.comp_inv_eq, Category.assoc, hψ, Iso.inv_hom_id_assoc]
              rw [← G.obj.map_comp_assoc, e, G.obj.map_comp_assoc, reassoc_of% (hσ f),
                ← G'.obj.map_comp, hψ, G'.obj.map_comp]
              simp only [Category.assoc] }
        have hη : ∀ p, η.hom.app (B₀.obj p) = σ p := fun p => by
          rw [← cancel_mono (G'.obj.map (ψ p).hom), ← η.hom.naturality]
          change G.obj.map (ψ p).hom ≫ G.obj.map (ψ p).inv ≫ _ = _
          rw [← G.obj.map_comp_assoc, Iso.hom_inv_id, G.obj.map_id, Category.id_comp]
        exact ⟨η, ObjectProperty.hom_ext _ (balancedFunctor_hom_ext hV hV' r l hΞ
          (hF := ((postcompBalanced k L' B hB).obj G).property)
          (hF' := ((postcompBalanced k L' B hB).obj G').property) _ _ hη)⟩⟩
      essSurj := ⟨fun Γ => by
        let G : (cocontinuousLinear k L L').FullSubcategory :=
          ⟨(S ⋙ V') ⋙ Γ.obj.functor.obj (V.obj y₀), hS.comp k (Γ.property.1 _)⟩
        have hG := G.property.isRightExactLinear k
        obtain ⟨eΓ⟩ := hΞ L' (Γ.obj.restrictData r l)
        obtain ⟨φ⟩ := hiso L' _ Γ.obj ((postcompBalanced k L' B hB).obj G).property Γ.property
          (((B.restrictDataPostcompIso r l G.obj hG).trans (eB.postcomp G.obj)).trans eΓ.symm)
        exact ⟨G, ⟨ObjectProperty.isoMk _ φ⟩⟩⟩ }

end BraidedDualizability.TensDual
