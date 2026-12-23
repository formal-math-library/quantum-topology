/-
A relative Deligne–Kelly tensor product recognised by a section.
-/
import Canon.Lemmas.PrTensor.Tensor
import Canon.PrTensor.Bimodule
import Canon.TensorCat.BalancedCategory

/-!
# Relative Deligne–Kelly products with a section

* `BraidedDualizability.isRelativeDeligneKellyProduct_of_section`: a cocontinuous balanced
  functor `B : M × N → Q` is universal when it has a cocontinuous linear section
  `q ↦ (S q, n₀)` and every `y : N` is, coherently, some `L y ⊙ n₀` with
  `x ⊙ L y ≅ S (B (x, y))`.
* `BraidedDualizability.isRelativeDeligneKellyProduct_of_adjoints`: such data given by fully
  faithful right adjoints of `x ↦ B (x, n₀)` and `a ↦ a ⊙ n₀`.
-/

namespace BraidedDualizability

open CategoryTheory MonoidalCategory PrTensor TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k]
variable {A : Type (u + 1)} [Category.{u} A] [MonoidalCategory A]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  [MonoidalRightAction A M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction A N]
variable {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q]

/-- A cocontinuous balanced functor `B : M × N → Q` is a relative Deligne–Kelly product when
`B (S q, n₀) ≅ q` for a cocontinuous linear `S : Q ⥤ M` and an object `n₀`, every `y` is
`L y ⊙ n₀` compatibly with the action, and `x ⊙ L y ≅ S (B (x, y))` compatibly with the
balancing. -/
theorem isRelativeDeligneKellyProduct_of_section (B : TensorCat.BalancedFunctor k A M N Q)
    (hQ : IsLocallyPresentable.{u} Q) (hB : IsCocontinuousBilinear k B.functor)
    (S : Q ⥤ M) (hS : IsCocontinuousLinear k S) (n₀ : N)
    (ε : S ⋙ B.functor.flip.obj n₀ ≅ 𝟭 Q)
    (L : N ⥤ A) (ψ : ∀ y, L.obj y ⊙ₗ n₀ ≅ y)
    (hψ : ∀ {y y' : N} (g : y ⟶ y'), L.map g ⊵ₗ n₀ ≫ (ψ y').hom = (ψ y).hom ≫ g)
    (e : ∀ x y, x ⊙ᵣ L.obj y ≅ S.obj ((B.functor.obj x).obj y))
    (he₁ : ∀ {x x' : M} (f : x ⟶ x') (y : N), f ⊵ᵣ L.obj y ≫ (e x' y).hom =
      (e x y).hom ≫ S.map ((B.functor.map f).app y))
    (he₂ : ∀ (x : M) {y y' : N} (g : y ⟶ y'), x ⊴ᵣ L.map g ≫ (e x y').hom =
      (e x y).hom ≫ S.map ((B.functor.obj x).map g))
    (l : ∀ a y, a ⊗ L.obj y ⟶ L.obj (a ⊙ₗ y))
    (hl : ∀ a y, l a y ⊵ₗ n₀ ≫ (ψ (a ⊙ₗ y)).hom =
      (αₗ a (L.obj y) n₀).hom ≫ a ⊴ₗ (ψ y).hom)
    (hle : ∀ x a y, x ⊴ᵣ l a y ≫ (e x (a ⊙ₗ y)).hom =
      (αᵣ x a (L.obj y)).hom ≫ (e (x ⊙ᵣ a) y).hom ≫ S.map (B.balancing x a y).hom) :
    IsRelativeDeligneKellyProduct k B := by
  -- `c₁ (x, y) : B (x, y) ≅ B (S (B (x, y)), n₀)` and the automorphism `c` it gives
  let c₁ : ∀ x y, (B.functor.obj x).obj y ≅
      (B.functor.obj (S.obj ((B.functor.obj x).obj y))).obj n₀ := fun x y =>
    (B.functor.obj x).mapIso (ψ y).symm ≪≫ (B.balancing x (L.obj y) n₀).symm ≪≫
      (B.functor.mapIso (e x y)).app n₀
  refine ⟨hQ, hB, fun L' _ _ _ _ => ?_⟩
  exact
    { faithful := ⟨fun {G G'} θ θ' h => by
        apply ObjectProperty.hom_ext
        ext q
        have h₀ : θ.hom.app ((S ⋙ B.functor.flip.obj n₀).obj q) =
            θ'.hom.app ((S ⋙ B.functor.flip.obj n₀).obj q) :=
          congrArg (fun t => (t.hom.natTrans.app (S.obj q)).app n₀) h
        have n₁ := θ.hom.naturality (ε.hom.app q)
        have n₂ := θ'.hom.naturality (ε.hom.app q)
        rw [← cancel_epi (G.obj.map (ε.hom.app q))]
        exact n₁.trans ((congrArg (· ≫ _) h₀).trans n₂.symm)⟩
      full := ⟨fun {G G'} τ => by
        let θ : ∀ (x : M) (y : N), G.obj.obj ((B.functor.obj x).obj y) ⟶
            G'.obj.obj ((B.functor.obj x).obj y) := fun x y => (τ.hom.natTrans.app x).app y
        have hθ₁ : ∀ {x x' : M} (f : x ⟶ x') (y : N),
            G.obj.map ((B.functor.map f).app y) ≫ θ x' y =
              θ x y ≫ G'.obj.map ((B.functor.map f).app y) :=
          fun f y => congrArg (fun t => t.app y) (τ.hom.natTrans.naturality f)
        have hθ₂ : ∀ (x : M) {y y' : N} (g : y ⟶ y'),
            G.obj.map ((B.functor.obj x).map g) ≫ θ x y' =
              θ x y ≫ G'.obj.map ((B.functor.obj x).map g) :=
          fun x _ _ g => (τ.hom.natTrans.app x).naturality g
        have hθ₃ : ∀ x a y, G.obj.map (B.balancing x a y).hom ≫ θ x (a ⊙ₗ y) =
            θ (x ⊙ᵣ a) y ≫ G'.obj.map (B.balancing x a y).hom := fun x a y => τ.hom.comm x a y
        have hθ₃' : ∀ x a y, G.obj.map (B.balancing x a y).inv ≫ θ (x ⊙ᵣ a) y =
            θ x (a ⊙ₗ y) ≫ G'.obj.map (B.balancing x a y).inv := fun x a y => by
          rw [← cancel_mono (G'.obj.map (B.balancing x a y).hom), Category.assoc, ← hθ₃,
            ← G.obj.map_comp_assoc, Iso.inv_hom_id, G.obj.map_id, Category.id_comp,
            Category.assoc, ← G'.obj.map_comp, Iso.inv_hom_id, G'.obj.map_id, Category.comp_id]
        have hc₁ : ∀ x y, G.obj.map (c₁ x y).hom ≫ θ (S.obj ((B.functor.obj x).obj y)) n₀ =
            θ x y ≫ G'.obj.map (c₁ x y).hom := fun x y => by
          simp only [c₁, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_hom,
            Functor.map_comp, Category.assoc]
          rw [hθ₁, reassoc_of% (hθ₃' x (L.obj y) n₀), reassoc_of% (hθ₂ x (ψ y).inv)]
        let α : G ⟶ G' := ObjectProperty.homMk
          { app := fun q =>
              G.obj.map (ε.inv.app q) ≫ θ (S.obj q) n₀ ≫ G'.obj.map (ε.hom.app q)
            naturality := fun q q' f => by
              have n₁ : f ≫ ε.inv.app q' = ε.inv.app q ≫ (B.functor.map (S.map f)).app n₀ :=
                ε.inv.naturality f
              have n₂ : (B.functor.map (S.map f)).app n₀ ≫ ε.hom.app q' = ε.hom.app q ≫ f :=
                ε.hom.naturality f
              rw [← G.obj.map_comp_assoc, n₁, G.obj.map_comp_assoc, reassoc_of% (hθ₁ (S.map f) n₀),
                ← G'.obj.map_comp, n₂, G'.obj.map_comp]
              simp only [Category.assoc] }
        refine ⟨α, ObjectProperty.hom_ext _ ?_⟩
        apply BalancedFunctor.Hom.ext
        ext x y
        change α.hom.app ((B.functor.obj x).obj y) = θ x y
        let c : (B.functor.obj x).obj y ≅ (B.functor.obj x).obj y := c₁ x y ≪≫ ε.app _
        rw [← cancel_mono (G'.obj.map c.hom), ← α.hom.naturality]
        change G.obj.map ((c₁ x y).hom ≫ ε.hom.app _) ≫ G.obj.map (ε.inv.app _) ≫
            θ (S.obj ((B.functor.obj x).obj y)) n₀ ≫ G'.obj.map (ε.hom.app _) =
          θ x y ≫ G'.obj.map ((c₁ x y).hom ≫ ε.hom.app _)
        rw [← G.obj.map_comp_assoc, Category.assoc, ε.hom_inv_id_app]
        erw [Category.comp_id]
        rw [reassoc_of% (hc₁ x y), G'.obj.map_comp]⟩
      essSurj := ⟨fun Γ => by
        let H : (cocontinuousLinear k Q L').FullSubcategory :=
          ⟨S ⋙ Γ.obj.functor.flip.obj n₀, hS.comp k (Γ.property.2 n₀)⟩
        let i : ∀ x y, (Γ.obj.functor.obj (S.obj ((B.functor.obj x).obj y))).obj n₀ ≅
            (Γ.obj.functor.obj x).obj y := fun x y =>
          (Γ.obj.functor.mapIso (e x y).symm).app n₀ ≪≫ Γ.obj.balancing x (L.obj y) n₀ ≪≫
            (Γ.obj.functor.obj x).mapIso (ψ y)
        have bn₁ : ∀ {x x' : M} (f : x ⟶ x') (a : A),
            (Γ.obj.functor.map (f ⊵ᵣ a)).app n₀ ≫ (Γ.obj.balancing x' a n₀).hom =
              (Γ.obj.balancing x a n₀).hom ≫ (Γ.obj.functor.map f).app (a ⊙ₗ n₀) := by
          intro x x' f a
          simpa using Γ.obj.balancing_naturality f (𝟙 a) (𝟙 n₀)
        have bn₂ : ∀ (x : M) {a a' : A} (g : a ⟶ a'),
            (Γ.obj.functor.map (x ⊴ᵣ g)).app n₀ ≫ (Γ.obj.balancing x a' n₀).hom =
              (Γ.obj.balancing x a n₀).hom ≫ (Γ.obj.functor.obj x).map (g ⊵ₗ n₀) := by
          intro x a a' g
          simpa using Γ.obj.balancing_naturality (𝟙 x) g (𝟙 n₀)
        have bn₃ : ∀ (x : M) (a : A) {n n' : N} (g : n ⟶ n'),
            (Γ.obj.functor.obj (x ⊙ᵣ a)).map g ≫ (Γ.obj.balancing x a n').hom =
              (Γ.obj.balancing x a n).hom ≫ (Γ.obj.functor.obj x).map (a ⊴ₗ g) := by
          intro x a n n' g
          simpa using Γ.obj.balancing_naturality (𝟙 x) (𝟙 a) g
        have mc : ∀ {m₁ m₂ m₃ m₄ : M} {p : m₁ ⟶ m₂} {q : m₂ ⟶ m₄} {p' : m₁ ⟶ m₃}
            {q' : m₃ ⟶ m₄}, p ≫ q = p' ≫ q' →
              (Γ.obj.functor.map p).app n₀ ≫ (Γ.obj.functor.map q).app n₀ =
                (Γ.obj.functor.map p').app n₀ ≫ (Γ.obj.functor.map q').app n₀ := fun h => by
          rw [← NatTrans.comp_app, ← Functor.map_comp, h, Functor.map_comp, NatTrans.comp_app]
        have hi₁ : ∀ {x x' : M} (f : x ⟶ x') (y : N),
            (Γ.obj.functor.map (S.map ((B.functor.map f).app y))).app n₀ ≫ (i x' y).hom =
              (i x y).hom ≫ (Γ.obj.functor.map f).app y := by
          intro x x' f y
          have m := mc (show S.map ((B.functor.map f).app y) ≫ (e x' y).inv =
              (e x y).inv ≫ f ⊵ᵣ L.obj y by
            rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, he₁])
          simp only [i, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Iso.symm_hom,
            Category.assoc]
          rw [reassoc_of% m, reassoc_of% (bn₁ f (L.obj y)), ← (Γ.obj.functor.map f).naturality]
        have hi₂ : ∀ (x : M) {y y' : N} (g : y ⟶ y'),
            (Γ.obj.functor.map (S.map ((B.functor.obj x).map g))).app n₀ ≫ (i x y').hom =
              (i x y).hom ≫ (Γ.obj.functor.obj x).map g := by
          intro x y y' g
          have m := mc (show S.map ((B.functor.obj x).map g) ≫ (e x y').inv =
              (e x y).inv ≫ x ⊴ᵣ L.map g by
            rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, he₂])
          simp only [i, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Iso.symm_hom,
            Category.assoc]
          rw [reassoc_of% m, reassoc_of% (bn₂ x (L.map g)), ← Functor.map_comp, hψ,
            Functor.map_comp]
        have hi₃ : ∀ x a y,
            (Γ.obj.functor.map (S.map (B.balancing x a y).hom)).app n₀ ≫ (i x (a ⊙ₗ y)).hom =
              (i (x ⊙ᵣ a) y).hom ≫ (Γ.obj.balancing x a y).hom := by
          intro x a y
          have m := mc (show S.map (B.balancing x a y).hom ≫ (e x (a ⊙ₗ y)).inv =
              (e (x ⊙ᵣ a) y).inv ≫ (αᵣ x a (L.obj y)).inv ≫ x ⊴ᵣ l a y by
            rw [Iso.comp_inv_eq, Category.assoc, Category.assoc, hle, Iso.inv_hom_id_assoc,
              Iso.inv_hom_id_assoc])
          have p := Γ.obj.pentagon x a (L.obj y) n₀
          simp only [i, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Iso.symm_hom,
            Category.assoc]
          simp only [Functor.map_comp, NatTrans.comp_app] at m
          rw [reassoc_of% m, reassoc_of% (bn₂ x (l a y)), ← (Γ.obj.functor.obj x).map_comp, hl,
            (Γ.obj.functor.obj x).map_comp, ← reassoc_of% p,
            ← NatTrans.comp_app_assoc (Γ.obj.functor.map (αᵣ x a (L.obj y)).inv),
            ← Γ.obj.functor.map_comp,
            Iso.inv_hom_id, Γ.obj.functor.map_id, NatTrans.id_app, Category.id_comp, bn₃]
        let φ : ((postcompBalanced k L' B hB).obj H).obj.functor ≅ Γ.obj.functor :=
          NatIso.ofComponents (fun x => NatIso.ofComponents (fun y => i x y) (hi₂ x))
            fun f => NatTrans.ext (funext fun y => hi₁ f y)
        exact ⟨H, ⟨ObjectProperty.isoMk _ (BalancedFunctor.isoMk φ hi₃)⟩⟩⟩ }

/-- A cocontinuous balanced functor `B : M × N → Q` is a relative Deligne–Kelly product when,
for some `n₀ : N`, the functors `x ↦ B (x, n₀)` and `a ↦ a ⊙ n₀` have fully faithful right
adjoints `S`, cocontinuous linear, and `L`, and the comparison `x ⊙ L y ⟶ S (B (x, y))` given
by the balancing is invertible. -/
theorem isRelativeDeligneKellyProduct_of_adjoints (B : TensorCat.BalancedFunctor k A M N Q)
    (hQ : IsLocallyPresentable.{u} Q) (hB : IsCocontinuousBilinear k B.functor) (n₀ : N)
    {S : Q ⥤ M} (hS : IsCocontinuousLinear k S) (adjS : B.functor.flip.obj n₀ ⊣ S)
    [IsIso adjS.counit] {L : N ⥤ A}
    (adjL : (MonoidalLeftAction.curriedAction A N).flip.obj n₀ ⊣ L) [IsIso adjL.counit]
    (he : ∀ x y, IsIso (adjS.homEquiv (x ⊙ᵣ L.obj y) ((B.functor.obj x).obj y)
      ((B.balancing x (L.obj y) n₀).hom ≫ (B.functor.obj x).map (adjL.counit.app y)))) :
    IsRelativeDeligneKellyProduct k B := by
  let ψ : ∀ y, L.obj y ⊙ₗ n₀ ⟶ y := fun y => adjL.counit.app y
  let φ : ∀ x y, (B.functor.obj (x ⊙ᵣ L.obj y)).obj n₀ ⟶ (B.functor.obj x).obj y := fun x y =>
    (B.balancing x (L.obj y) n₀).hom ≫ (B.functor.obj x).map (ψ y)
  let e : ∀ x y, x ⊙ᵣ L.obj y ≅ S.obj ((B.functor.obj x).obj y) := fun x y =>
    @asIso _ _ _ _ (adjS.homEquiv _ _ (φ x y)) (he x y)
  let l : ∀ a y, a ⊗ L.obj y ⟶ L.obj (a ⊙ₗ y) := fun a y =>
    adjL.homEquiv _ _ ((αₗ a (L.obj y) n₀).hom ≫ a ⊴ₗ adjL.counit.app y)
  have hl : ∀ a y, l a y ⊵ₗ n₀ ≫ ψ (a ⊙ₗ y) = (αₗ a (L.obj y) n₀).hom ≫ a ⊴ₗ ψ y := fun a y =>
    (adjL.homEquiv_counit _ _ _).symm.trans (Equiv.symm_apply_apply _ _)
  refine isRelativeDeligneKellyProduct_of_section B hQ hB S hS n₀ (asIso adjS.counit) L
    (fun y => (asIso adjL.counit).app y) (fun g => adjL.counit.naturality g) e ?_ ?_ l hl ?_
  · intro x x' f y
    refine (adjS.homEquiv_naturality_left _ _).symm.trans
      ((congrArg _ ?_).trans (adjS.homEquiv_naturality_right _ _))
    change (B.functor.map (f ⊵ᵣ L.obj y)).app n₀ ≫ φ x' y =
      φ x y ≫ (B.functor.map f).app y
    have h : (B.functor.map (f ⊵ᵣ L.obj y)).app n₀ ≫ (B.balancing x' (L.obj y) n₀).hom =
        (B.balancing x (L.obj y) n₀).hom ≫ (B.functor.map f).app (L.obj y ⊙ₗ n₀) := by
      simpa using B.balancing_naturality f (𝟙 (L.obj y)) (𝟙 n₀)
    simp only [φ, Category.assoc]
    rw [reassoc_of% h, (B.functor.map f).naturality]
  · intro x y y' g
    refine (adjS.homEquiv_naturality_left _ _).symm.trans
      ((congrArg _ ?_).trans (adjS.homEquiv_naturality_right _ _))
    change (B.functor.map (x ⊴ᵣ L.map g)).app n₀ ≫ φ x y' =
      φ x y ≫ (B.functor.obj x).map g
    have h : (B.functor.map (x ⊴ᵣ L.map g)).app n₀ ≫ (B.balancing x (L.obj y') n₀).hom =
        (B.balancing x (L.obj y) n₀).hom ≫ (B.functor.obj x).map (L.map g ⊵ₗ n₀) := by
      simpa using B.balancing_naturality (𝟙 x) (L.map g) (𝟙 n₀)
    have hc : L.map g ⊵ₗ n₀ ≫ ψ y' = ψ y ≫ g := adjL.counit.naturality g
    simp only [φ, Category.assoc]
    rw [reassoc_of% h, ← Functor.map_comp, hc, Functor.map_comp]
  · intro x a y
    refine (adjS.homEquiv_naturality_left _ _).symm.trans
      ((congrArg _ ?_).trans ((adjS.homEquiv_naturality_left _ _).trans
        (congrArg _ (adjS.homEquiv_naturality_right _ _))))
    change (B.functor.map (x ⊴ᵣ l a y)).app n₀ ≫ φ x (a ⊙ₗ y) =
      (B.functor.map (αᵣ x a (L.obj y)).hom).app n₀ ≫ φ (x ⊙ᵣ a) y ≫ (B.balancing x a y).hom
    have h : (B.functor.map (x ⊴ᵣ l a y)).app n₀ ≫ (B.balancing x (L.obj (a ⊙ₗ y)) n₀).hom =
        (B.balancing x (a ⊗ L.obj y) n₀).hom ≫ (B.functor.obj x).map (l a y ⊵ₗ n₀) := by
      simpa using B.balancing_naturality (𝟙 x) (l a y) (𝟙 n₀)
    have h' : (B.functor.obj (x ⊙ᵣ a)).map (ψ y) ≫ (B.balancing x a y).hom =
        (B.balancing x a (L.obj y ⊙ₗ n₀)).hom ≫ (B.functor.obj x).map (a ⊴ₗ ψ y) := by
      simpa using B.balancing_naturality (𝟙 x) (𝟙 a) (ψ y)
    simp only [φ, Category.assoc]
    rw [h', reassoc_of% h, ← Functor.map_comp, hl, Functor.map_comp,
      reassoc_of% (B.pentagon x a (L.obj y) n₀)]

end BraidedDualizability
