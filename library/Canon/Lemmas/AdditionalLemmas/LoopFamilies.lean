import Canon.Lemmas.AdditionalLemmas.NerveFamilies
import Canon.Lemmas.HigherCat.TwoCocyclesKan
import Canon.Lemmas.InfinityCat.TwoCells
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.CategoryTheory.SingleObj

/-!
# A family of loops of `K(ℤ/2, 2)` that is not constant

The simplicial set `HigherCat.twoCocycles` is a model of `K(ℤ/2, 2)` with one vertex and one edge,
so any two of its loops are equal.  Families of loops need not be: a family over `K` is an edge of
`Fun(K, K(ℤ/2, 2))`, and its integral over a loop of `K` depends only on its homotopy class.

## Main results

* `AdditionalLemmas.LoopFamilies.integral_triangle`: the integral of a composite is the sum of the
  integrals.
* `AdditionalLemmas.LoopFamilies.cls_familyLoop_ne_id`: a family of loops over the circle that is not
  homotopic to the constant one.
* `AdditionalLemmas.LoopFamilies.ne_cls_twist`: in a product with `K(ℤ/2, 2)` this family does not factor
  through a constant one.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite
  SSet HigherCat

namespace AdditionalLemmas.LoopFamilies

noncomputable section

/-- The families over `K` of simplices of `K(ℤ/2, 2)` that are constant. -/
abbrev constant (K : SSet.{0}) : (twoCocycles : SSet.{0}) ⟶ (ihom K).obj (twoCocycles : SSet.{0}) :=
  curry (snd K (twoCocycles : SSet.{0}))

variable {K : SSet.{0}} (κ : K _⦋1⦌)

/-- The restriction of a simplex of `Fun(K, K(ℤ/2, 2))` to an edge of `K`. -/
def restrict {n : ℕ} (α : ((ihom K).obj (twoCocycles : SSet.{0})) _⦋n⦌) :
    (Δ[1] ⊗ Δ[n] : SSet.{0}) ⟶ (twoCocycles : SSet.{0}) :=
  (SSet.yonedaEquiv.symm κ ▷ Δ[n]) ≫ uncurry (SSet.yonedaEquiv.symm α)

/-- Restriction to an edge of `K` is compatible with faces. -/
theorem restrict_δ {n : ℕ} (α : ((ihom K).obj (twoCocycles : SSet.{0})) _⦋n + 1⦌)
    (i : Fin (n + 2)) : restrict κ (((ihom K).obj (twoCocycles : SSet.{0})).δ i α) =
      (Δ[1] ◁ stdSimplex.δ i) ≫ restrict κ α := by
  have h : SSet.yonedaEquiv.symm (((ihom K).obj (twoCocycles : SSet.{0})).δ i α) =
      stdSimplex.δ i ≫ SSet.yonedaEquiv.symm α :=
    SSet.yonedaEquiv.injective (by
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply])
  rw [restrict, restrict, h, uncurry_natural_left, whisker_exchange_assoc]

/-- The value on the triangle `(a, b)` of the square of the restriction of `α` to `κ`. -/
abbrev value (α : ((ihom K).obj (twoCocycles : SSet.{0})) _⦋1⦌) (a b : Fin 4) : Bool :=
  cochainOf (restrict κ α ≫ twoCocycles.ι) (stdSimplex.objMk₁ a, stdSimplex.objMk₁ b)

/-- The integral over the edge `κ` of `K` of a family of loops: the sum of its values on the two
triangles of the square. -/
def integral (α : ((ihom K).obj (twoCocycles : SSet.{0})) _⦋1⦌) : Bool :=
  value κ α 2 1 ^^ value κ α 1 2

/-- The integral over a loop of a composite family is the sum of the integrals. -/
theorem integral_triangle (hκ : K.δ 0 κ = K.δ 1 κ)
    (T : ((ihom K).obj (twoCocycles : SSet.{0})) _⦋2⦌) :
    (integral κ (((ihom K).obj (twoCocycles : SSet.{0})).δ 2 T) ^^
      integral κ (((ihom K).obj (twoCocycles : SSet.{0})).δ 0 T)) =
        integral κ (((ihom K).obj (twoCocycles : SSet.{0})).δ 1 T) := by
  let F : Fin 4 → Fin 3 → Bool := fun j k => cochainOf (restrict κ T ≫ twoCocycles.ι)
    ((Δ[1] ⊗ Δ[2] : SSet.{0}).δ j (prismSimplex k))
  have key : ∀ (i : Fin 3) (a b j : Fin 4) (k : Fin 3),
      (∀ l : Fin 3, (stdSimplex.objMk₁.{0} (n := 2) a) l =
        ((Δ[1] ⊗ Δ[2] : SSet.{0}).δ j (prismSimplex k)).1 l) →
      (∀ l : Fin 3, (stdSimplex.δ i).app (op ⦋2⦌) (stdSimplex.objMk₁.{0} b) l =
        ((Δ[1] ⊗ Δ[2] : SSet.{0}).δ j (prismSimplex k)).2 l) →
      value κ (((ihom K).obj (twoCocycles : SSet.{0})).δ i T) a b = F j k :=
    fun i a b j k h₁ h₂ => (congrArg (fun G : (Δ[1] ⊗ Δ[1] : SSet.{0}) ⟶ (twoCocycles : SSet.{0}) =>
      cochainOf (G ≫ twoCocycles.ι) (stdSimplex.objMk₁ a, stdSimplex.objMk₁ b))
        (restrict_δ κ T i)).trans (congrArg (cochainOf (restrict κ T ≫ twoCocycles.ι))
          (Prod.ext (stdSimplex.ext _ _ h₁) (stdSimplex.ext _ _ h₂)))
  have hend : F 3 2 = F 0 0 := by
    have hv : ∀ (j : Fin 2) (t : (Δ[1] : SSet.{0}) _⦋2⦌),
        t = stdSimplex.objEquiv.symm (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0 ≫ SimplexCategory.δ j) →
        (SSet.yonedaEquiv.symm κ).app (op ⦋2⦌) t =
          K.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op (K.δ j κ) := fun j t ht => by
      rw [ht, yonedaEquiv_symm_app_objEquiv_symm, op_comp, Functor.map_comp_apply]
      rfl
    have h₀ := hv 1 ((Δ[1] ⊗ Δ[2] : SSet.{0}).δ 3 (prismSimplex 2)).1
      (stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)
    have h₁ := hv 0 ((Δ[1] ⊗ Δ[2] : SSet.{0}).δ 0 (prismSimplex 0)).1
      (stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)
    have h₂ : ((Δ[1] ⊗ Δ[2] : SSet.{0}).δ 3 (prismSimplex 2)).2 =
        ((Δ[1] ⊗ Δ[2] : SSet.{0}).δ 0 (prismSimplex 0)).2 :=
      stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl
    exact congrArg (cochainOf (uncurry (SSet.yonedaEquiv.symm T) ≫ twoCocycles.ι))
      (Prod.ext (h₀.trans ((congrArg _ hκ.symm).trans h₁.symm)) h₂)
  have h := cochainOf_prism (restrict κ T)
  simp only [prismSides, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil] at h
  change (F 3 2 ^^ F 0 0) = _ at h
  rw [hend, Bool.xor_self] at h
  rw [integral, integral, integral, key 2 2 1 3 1 (by decide) (by decide),
    key 2 1 2 3 0 (by decide) (by decide), key 0 2 1 0 2 (by decide) (by decide),
    key 0 1 2 0 1 (by decide) (by decide), key 1 2 1 1 2 (by decide) (by decide),
    key 1 1 2 2 0 (by decide) (by decide)]
  have sum : ∀ a b c d e f : Bool, false = (a ^^ (b ^^ (c ^^ (d ^^ (e ^^ (f ^^ false)))))) →
      ((d ^^ f) ^^ (a ^^ c)) = (b ^^ e) := by decide
  exact sum _ _ _ _ _ _ h

/-! ### A family of loops over the circle -/

/-- The one-object groupoid with automorphism group `ℤ/2`. -/
abbrev Circle : Type := SingleObj (Multiplicative (ZMod 2))

/-- The loop of the nerve of `Circle` given by the nonzero element of `ℤ/2`. -/
abbrev loop : (nerve Circle) _⦋1⦌ :=
  ComposableArrows.mk₁ (X₀ := (SingleObj.star _ : Circle)) (X₁ := SingleObj.star _)
    (Multiplicative.ofAdd (1 : ZMod 2))

/-- The value on a triangle of the cup product of the cocycles of the circle and of the interval. -/
def cup (y : (nerve Circle ⊗ Δ[1] : SSet.{0}) _⦋2⦌) : Bool :=
  decide (y.2 0 ≠ y.2 1) && decide ((show Multiplicative (ZMod 2) from y.1.map' 1 2) ≠ 1)

/-- The cup product vanishes on degenerate triangles. -/
theorem cup_σ (i : Fin 2) (z : (nerve Circle ⊗ Δ[1] : SSet.{0}) _⦋1⦌) :
    cup ((nerve Circle ⊗ Δ[1] : SSet.{0}).σ i z) = false := by
  fin_cases i
  · exact (Bool.and_eq_false_iff).2 (Or.inl (decide_eq_false fun h => h rfl))
  · exact (Bool.and_eq_false_iff).2 (Or.inr (decide_eq_false fun h => h (z.1.map_id 1)))

/-- The cup product is a cocycle. -/
theorem cup_δ (y : (nerve Circle ⊗ Δ[1] : SSet.{0}) _⦋3⦌) :
    ((cup ((nerve Circle ⊗ Δ[1] : SSet.{0}).δ 0 y) ^^
        cup ((nerve Circle ⊗ Δ[1] : SSet.{0}).δ 1 y)) ^^
      (cup ((nerve Circle ⊗ Δ[1] : SSet.{0}).δ 2 y) ^^
        cup ((nerve Circle ⊗ Δ[1] : SSet.{0}).δ 3 y))) = false := by
  have key : ∀ (a b c : Fin 2) (m n l : Multiplicative (ZMod 2)), l = n * m →
      (((decide (b ≠ c) && decide (n ≠ 1)) ^^ (decide (a ≠ c) && decide (n ≠ 1))) ^^
        ((decide (a ≠ b) && decide (l ≠ 1)) ^^ (decide (a ≠ b) && decide (m ≠ 1)))) = false := by
    decide
  let k : ComposableArrows Circle 3 := y.1
  exact key (y.2 0) (y.2 1) (y.2 2) (k.map' 1 2) (k.map' 2 3) (k.map' 1 3) (k.map'_comp 1 2 3)

/-- The family of loops of `K(ℤ/2, 2)` over the circle whose cochain is the cup product. -/
def familyMap : nerve Circle ⊗ Δ[1] ⟶ (twoCocycles : SSet.{0}) :=
  Subcomplex.lift (ofCochain cup cup_σ) (by
    rintro m _ ⟨y, rfl⟩ τ
    refine Eq.trans ?_ (cup_δ ((nerve Circle ⊗ Δ[1] : SSet.{0}).map (SimplexCategory.mkHom τ).op y))
    rfl)

/-- The family `familyMap` is constant at both ends of the interval. -/
theorem whiskerLeft_familyMap (i : Fin 2) (f : Δ[0] ⟶ (twoCocycles : SSet.{0})) :
    (nerve Circle ◁ stdSimplex.δ i) ≫ familyMap = snd (nerve Circle) Δ[0] ≫ f := by
  rw [← cancel_mono twoCocycles.ι]
  refine hom_ext_cochainOf fun y => ?_
  refine Eq.trans (b := false) ((cochainOf_ofCochain cup cup_σ _).trans ?_) ?_
  · exact (Bool.and_eq_false_iff).2 (Or.inl (decide_eq_false fun h => h
      (congrArg (SimplexCategory.δ i).toOrderHom (Subsingleton.elim (α := Fin 1) (y.2 0) (y.2 1)))))
  · have hy : y.2 = (Δ[0] : SSet.{0}).σ 0 ((Δ[0] : SSet.{0}).δ 0 y.2) :=
      stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _
    exact ((congrArg (cochainOf (f ≫ twoCocycles.ι)) hy).trans (cochainOf_σ _ 0 _)).symm

/-- The family of loops of `K(ℤ/2, 2)` over the circle, as an edge between constant families. -/
def familyLoop (v w : (twoCocycles : SSet.{0}) _⦋0⦌) :
    SSet.Edge ((constant (nerve Circle)).app _ v)
      ((constant (nerve Circle)).app _ w) :=
  have key : ∀ (i : Fin 2) (v : (twoCocycles : SSet.{0}) _⦋0⦌),
      ((ihom (nerve Circle)).obj (twoCocycles : SSet.{0})).δ i
        (SSet.yonedaEquiv (curry familyMap)) =
          (constant (nerve Circle)).app _ v := fun i v => by
    have h₁ : stdSimplex.δ i ≫ curry familyMap = SSet.yonedaEquiv.symm v ≫
        constant (nerve Circle) := by
      rw [← curry_natural_left, ← curry_natural_left, whiskerLeft_snd]
      exact congrArg curry (whiskerLeft_familyMap i _)
    rw [← stdSimplex.yonedaEquiv_δ_comp, h₁, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  SSet.Edge.mk (SSet.yonedaEquiv (curry familyMap)) (key 1 v) (key 0 w)

/-- The integral of the family over the loop is not zero. -/
theorem integral_familyLoop (v w : (twoCocycles : SSet.{0}) _⦋0⦌) :
    integral loop (familyLoop v w).edge = true := by
  have h : restrict loop (familyLoop v w).edge = (SSet.yonedaEquiv.symm loop ▷ Δ[1]) ≫ familyMap :=
    congrArg ((SSet.yonedaEquiv.symm loop ▷ Δ[1]) ≫ ·)
      ((congrArg uncurry (Equiv.symm_apply_apply _ _)).trans (uncurry_curry _))
  rw [integral, value, value, h]
  rfl

/-- The family of loops over the circle is not homotopic to the constant one. -/
theorem cls_familyLoop_ne_id (v : (twoCocycles : SSet.{0}) _⦋0⦌) :
    NerveFamilies.cls (familyLoop v v) ≠ 𝟙 _ := fun h => by
  have := quasicategory_twoCocycles
  obtain ⟨s⟩ := (InfinityCat.TwoCells.nonempty_compStruct_iff (SSet.Edge.id _) (SSet.Edge.id _)
    (familyLoop v v)).2 ((congrArg₂ (· ≫ ·) (Truncated.HomotopyCategory.homMk_id _)
      (Truncated.HomotopyCategory.homMk_id _)).trans ((Category.comp_id _).trans h.symm))
  have hs := integral_triangle loop (ComposableArrows.ext₀ rfl) s.simplex
  rw [s.d₂, s.d₀, s.d₁, Bool.xor_self, integral_familyLoop] at hs
  exact Bool.false_ne_true hs

/-- The integral of a constant family vanishes. -/
theorem integral_const (e : (twoCocycles : SSet.{0}) _⦋1⦌) :
    integral κ ((constant K).app _ e) = false := by
  have h : restrict κ ((constant K).app _ e) =
      snd Δ[1] Δ[1] ≫ SSet.yonedaEquiv.symm e := by
    have h' : SSet.yonedaEquiv.symm ((constant K).app _ e) =
        SSet.yonedaEquiv.symm e ≫ constant K :=
      SSet.yonedaEquiv.injective (by
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply])
    rw [restrict, h', uncurry_natural_left, uncurry_curry, whiskerLeft_snd, whiskerRight_snd_assoc]
  have hdim : (Δ[1] : SSet.{0}).HasDimensionLT 2 :=
    (inferInstance : (Δ[1] : SSet.{0}).HasDimensionLE 1)
  have hv : ∀ a b : Fin 4, value κ ((constant K).app _ e) a b = false :=
    fun a b => by
      rw [value, h, twoCocycles_hom_ext_of_hasDimensionLT (SSet.yonedaEquiv.symm e)
        (SSet.const ((twoCocycles : SSet.{0}).δ 0 e))]
      exact cochainOf_const _ _
  rw [integral, hv, hv]
  rfl

/-- The family of loops does not factor like a constant family: no family of morphisms fixes the
constant family `u` and carries the constant family `e` to it. -/
theorem not_exists_factor {a b m n : (twoCocycles : SSet.{0}) _⦋0⦌} (u : SSet.Edge b m)
    (u' : SSet.Edge a m) (e : SSet.Edge b n)
    (g : Truncated.HomotopyCategory.mk
        (V := (truncation 2).obj ((ihom (nerve Circle)).obj (twoCocycles : SSet.{0})))
          ((constant (nerve Circle)).app _ a) ⟶
      Truncated.HomotopyCategory.mk ((constant (nerve Circle)).app _ b))
    (h₁ : g ≫ NerveFamilies.cls (u.map (constant (nerve Circle))) =
      NerveFamilies.cls (u'.map (constant (nerve Circle)))) :
    g ≫ NerveFamilies.cls (e.map (constant (nerve Circle))) ≠
      NerveFamilies.cls (familyLoop a n) := fun h₂ => by
  have := quasicategory_twoCocycles
  obtain ⟨g, rfl⟩ := NerveFamilies.cls_surjective g
  obtain ⟨s⟩ := (InfinityCat.TwoCells.nonempty_compStruct_iff _ _ _).2 h₁
  obtain ⟨t⟩ := (InfinityCat.TwoCells.nonempty_compStruct_iff _ _ _).2 h₂
  have hs := integral_triangle loop (ComposableArrows.ext₀ rfl) s.simplex
  have ht := integral_triangle loop (ComposableArrows.ext₀ rfl) t.simplex
  rw [s.d₂, s.d₀, s.d₁] at hs
  rw [t.d₂, t.d₀, t.d₁, integral_familyLoop] at ht
  have hu := integral_const loop u.edge
  have hu' := integral_const loop u'.edge
  have he := integral_const loop e.edge
  change (_ ^^ integral loop ((constant (nerve Circle)).app _ u.edge)) =
    integral loop ((constant (nerve Circle)).app _ u'.edge) at hs
  change (_ ^^ integral loop ((constant (nerve Circle)).app _ e.edge)) = true at ht
  rw [hu, hu', Bool.xor_false] at hs
  rw [he, hs] at ht
  exact Bool.false_ne_true ht

/-! ### Families in a product -/

/-- The family in a product with the given components. -/
def pairing {K C X : SSet.{0}} {n : SimplexCategoryᵒᵖ} (α : ((ihom K).obj C).obj n)
    (β : ((ihom K).obj X).obj n) : ((ihom K).obj (C ⊗ X)).obj n :=
  Functor.HomObj.mk (fun m θ => ↾fun κ => (NerveFamilies.val α θ κ, NerveFamilies.val β θ κ))
    (fun ψ θ => by
      ext κ
      exact (Prod.ext (NerveFamilies.map_val α θ κ ψ) (NerveFamilies.map_val β θ κ ψ)).symm)

/-- The family of morphisms of a product whose components are a constant family and the family of
loops. -/
def twist {C : SSet.{0}} {a b : (C ⊗ (twoCocycles : SSet.{0}) : SSet.{0}) _⦋0⦌}
    (e : SSet.Edge a b) :
    SSet.Edge ((curry (snd (nerve Circle) (C ⊗ (twoCocycles : SSet.{0})))).app _ a)
      ((curry (snd (nerve Circle) (C ⊗ (twoCocycles : SSet.{0})))).app _ b) :=
  SSet.Edge.mk (pairing ((curry (snd (nerve Circle) C)).app _ e.edge.1) (familyLoop a.2 b.2).edge)
    (congrArg₂ pairing ((δ_naturality_apply _ 1 e.edge.1).symm.trans
      (congrArg ((curry (snd (nerve Circle) C)).app _) (congrArg Prod.fst e.src_eq)))
        (familyLoop a.2 b.2).src_eq)
    (congrArg₂ pairing ((δ_naturality_apply _ 0 e.edge.1).symm.trans
      (congrArg ((curry (snd (nerve Circle) C)).app _) (congrArg Prod.fst e.tgt_eq)))
        (familyLoop a.2 b.2).tgt_eq)

/-- The twist of a morphism lies over the constant family at the image of the morphism. -/
theorem map_twist {C S : SSet.{0}} (q : C ⟶ S)
    {a b : (C ⊗ (twoCocycles : SSet.{0}) : SSet.{0}) _⦋0⦌} (e : SSet.Edge a b) :
    ((ihom (nerve Circle)).map (fst C (twoCocycles : SSet.{0}) ≫ q)).app _ (twist e).edge =
      (curry (snd (nerve Circle) S)).app _
        ((fst C (twoCocycles : SSet.{0}) ≫ q).app _ e.edge) :=
  NerveFamilies.val_ext fun _ θ _ => NatTrans.naturality_apply q θ e.edge.1

/-- No family of morphisms of a product with `K(ℤ/2, 2)` fixes the constant family `u` and carries
the constant family `e` to its twist. -/
theorem ne_cls_twist {C : SSet.{0}} {a b m n : (C ⊗ (twoCocycles : SSet.{0}) : SSet.{0}) _⦋0⦌}
    (u : SSet.Edge b m) (u' : SSet.Edge a m) (e : SSet.Edge b n) (e' : SSet.Edge a n)
    (g : Truncated.HomotopyCategory.mk
        (V := (truncation 2).obj ((ihom (nerve Circle)).obj (C ⊗ (twoCocycles : SSet.{0}))))
          ((curry (snd (nerve Circle) (C ⊗ (twoCocycles : SSet.{0})))).app _ a) ⟶
      Truncated.HomotopyCategory.mk
        ((curry (snd (nerve Circle) (C ⊗ (twoCocycles : SSet.{0})))).app _ b))
    (h₁ : g ≫ NerveFamilies.cls
        (u.map (curry (snd (nerve Circle) (C ⊗ (twoCocycles : SSet.{0}))))) =
      NerveFamilies.cls (u'.map (curry (snd (nerve Circle) (C ⊗ (twoCocycles : SSet.{0})))))) :
    g ≫ NerveFamilies.cls
        (e.map (curry (snd (nerve Circle) (C ⊗ (twoCocycles : SSet.{0}))))) ≠
      NerveFamilies.cls (twist e') := fun h₂ => by
  let Φ := (hoFunctor.map ((ihom (nerve Circle)).map (snd C (twoCocycles : SSet.{0})))).toFunctor
  exact not_exists_factor (u.map (snd C _)) (u'.map (snd C _)) (e.map (snd C _)) (Φ.map g)
    ((Φ.map_comp _ _).symm.trans (congrArg Φ.map h₁))
    ((Φ.map_comp _ _).symm.trans (congrArg Φ.map h₂))

end

end AdditionalLemmas.LoopFamilies
