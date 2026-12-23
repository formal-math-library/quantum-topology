/-
Simplicial spaces in whose levels every path is constant: criteria for the Segal condition and
for completeness.
-/
import Canon.AlgebraicTopology.SimplicialSpace.CompleteSegal

/-!
# Simplicial spaces in whose levels every path is constant

A simplicial set, each of its levels with the discrete topology, is a simplicial space in whose
levels every path is constant; so is its coreflection into Delta-generated spaces.  For such a
simplicial space `X` the homotopy fibre products of the Segal condition are the strict ones, and
the conditions on `X` can be read off the underlying simplicial set.

## Main statements

* `DeltaGenerated.weakHomotopyEquivalences_of_bijective`: a bijective map onto a space in which
  every path is constant is a weak homotopy equivalence.
* `TopCat.eq_of_joined_discrete`, `TopCat.eq_of_joined_toDeltaGenerated`: every path of a
  discrete space is constant, and the coreflection into Delta-generated spaces keeps this
  property.
* `CategoryTheory.SimplicialObject.isSegalSpace_of_forall_joined_eq`: if every path of `X₀` and
  of `X₁` is constant and every chain of `n` composable edges is the spine of exactly one
  `n`-simplex, then `X` is a Segal space.
* `CategoryTheory.SimplicialObject.isInvertible_σ`: the degenerate edges of a simplicial space
  are invertible.
* `CategoryTheory.SimplicialObject.exists_reverse_of_isInvertible`: if every path of `X₀` is
  constant, an invertible edge from `x` to `y` has an edge from `y` to `x` beside it.
* `CategoryTheory.SimplicialObject.isComplete_of_forall_joined_eq`: if every path of `X₁` is
  constant and every invertible edge is degenerate, then `X` is complete.
* `OrderHom.exists_chain`, `OrderHom.ext_of_chain`: a chain of `n` composable edges of the nerve
  of a preorder is the spine of exactly one monotone map `[n] → P`.
-/

universe u

open CategoryTheory Opposite Simplicial SimplexCategory unitInterval

namespace DeltaGenerated

/-- **A bijection onto a space without paths.**  A morphism of Delta-generated spaces that is
bijective, onto a space in which every path is constant, is a weak homotopy equivalence: then
every path of the source is constant too, the path components of both spaces are their points,
and all the homotopy groups have one element. -/
theorem weakHomotopyEquivalences_of_bijective {A B : DeltaGenerated.{u}} (f : A ⟶ B)
    (hB : ∀ a b : B, Joined a b → a = b) (hf : Function.Bijective f.hom.hom) :
    weakHomotopyEquivalences f := by
  have key : ∀ a b : A, Joined (f.hom.hom a) (f.hom.hom b) → a = b := fun a b h =>
    hf.1 (hB _ _ h)
  refine ⟨⟨fun a b h => ?_, fun b => ?_⟩, fun n x => ⟨fun a b h => ?_, fun b => ?_⟩⟩
  · induction a with | mk a => ?_
    induction b with | mk b => ?_
    exact congrArg _ (key a b (Quotient.exact h))
  · induction b with | mk b => ?_
    obtain ⟨a, rfl⟩ := hf.2 b
    exact ⟨.mk a, rfl⟩
  · induction a using Quotient.inductionOn' with | h p => ?_
    induction b using Quotient.inductionOn' with | h q => ?_
    obtain ⟨H⟩ := Quotient.exact h
    have hpq : p = q := Subtype.ext (ContinuousMap.ext fun c => key _ _
      ⟨⟨⟨fun t => H (t, c), by fun_prop⟩, H.apply_zero c, H.apply_one c⟩⟩)
    rw [hpq]
  · induction b using Quotient.inductionOn' with | h q => ?_
    have hI : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.mp
      ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)
    have hq : ∀ c d : Fin n → I, q c = q d := fun c d =>
      hB _ _ ((PathConnectedSpace.joined c d).map q.1.continuous)
    obtain ⟨a, ha⟩ := hf.2 (q fun _ => 0)
    refine ⟨Quotient.mk' ⟨ContinuousMap.const _ a, fun t ht => hf.1 ?_⟩, ?_⟩
    · exact ha.trans ((hq _ t).trans (q.2 t ht))
    · refine congrArg (Quotient.mk' (s := GenLoop.Homotopic.setoid (Fin n) (f.hom.hom x)))
        (Subtype.ext (ContinuousMap.ext fun c => ?_))
      exact ha.trans (hq _ c)

end DeltaGenerated

namespace TopCat

/-- Every path of a discrete space is constant. -/
theorem eq_of_joined_discrete {Y : Type u} (a b : TopCat.discrete.obj Y) (h : Joined a b) :
    a = b := by
  obtain ⟨γ⟩ := h
  have hI : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)
  have hc := PreconnectedSpace.constant (Y := TopCat.discrete.obj Y) (α := I) inferInstance
    γ.continuous (x := 0) (y := 1)
  rwa [γ.source, γ.target] at hc

/-- The coreflection into Delta-generated spaces has the points of the given space and a finer
topology: if every path of a space is constant, so is every path of its coreflection. -/
theorem eq_of_joined_toDeltaGenerated {T : TopCat.{u}} (hT : ∀ a b : T, Joined a b → a = b)
    (a b : TopCat.toDeltaGenerated.obj T) (h : Joined a b) : a = b :=
  hT a b (h.map (DeltaGenerated.coreflectorAdjunction.counit.app T).hom.continuous)

end TopCat

namespace CategoryTheory.SimplicialObject

variable (X : SimplicialObject TopCat.{u})

/-- **The Segal condition without paths.**  Let `X` be a simplicial space such that every path
of `X₀` and of `X₁` is constant.  If for every `n` the spine map, which sends an `(n+1)`-simplex
to the chain of its `n + 1` consecutive edges, is injective, and every chain of edges
`e₀, …, eₙ` in which the target of each edge is the source of the next one is the spine of a
simplex, then `X` is a Segal space: the target of the homotopy Segal map has no paths but the
constant ones, and the homotopy Segal map is a bijection onto it. -/
theorem isSegalSpace_of_forall_joined_eq
    (h₀ : ∀ a b : X _⦋0⦌, Joined a b → a = b) (h₁ : ∀ a b : X _⦋1⦌, Joined a b → a = b)
    (hinj : ∀ (n : ℕ) (s t : X _⦋n + 1⦌),
      (∀ i : Fin (n + 1), X.map (mkOfSucc i).op s = X.map (mkOfSucc i).op t) → s = t)
    (hsurj : ∀ (n : ℕ) (e : Fin (n + 1) → X _⦋1⦌),
      (∀ i : Fin n, X.δ 0 (e i.castSucc) = X.δ 1 (e i.succ)) →
        ∃ s : X _⦋n + 1⦌, ∀ i, X.map (mkOfSucc i).op s = e i) :
    X.IsSegalSpace := by
  intro n
  have hconst : ∀ (γ : C(I, X _⦋0⦌)) (t : I), γ t = γ 0 := fun γ t =>
    h₀ _ _ ⟨⟨γ.comp ⟨fun s : I => ⟨(s : ℝ) * (t : ℝ), unitInterval.mul_mem s.2 t.2⟩,
      by fun_prop⟩, by simp, by simp⟩⟩ |>.symm
  refine DeltaGenerated.weakHomotopyEquivalences_of_bijective _
    (TopCat.eq_of_joined_toDeltaGenerated fun a b ⟨γ⟩ => ?_) ⟨fun s t h => ?_, ?_⟩
  · refine Subtype.ext (Prod.ext (funext fun i => h₁ _ _
      (Joined.map ⟨γ⟩ (f := fun e => e.1.1 i) (by fun_prop))) (funext fun i =>
        ContinuousMap.ext fun t => h₀ _ _
          (Joined.map ⟨γ⟩ (f := fun e => e.1.2 i t) (by fun_prop))))
  · have h' : X.homotopySegalMap n s = X.homotopySegalMap n t := h
    exact hinj n s t fun i => congrFun (congrArg (fun w => w.1.1) h') i
  · rintro ⟨⟨e, γ⟩, hγ⟩
    obtain ⟨s, hs⟩ := hsurj n e fun i => by
      rw [← (hγ i).1, ← (hγ i).2, hconst (γ i) 1]
    refine ⟨s, Subtype.ext (Prod.ext (funext hs) (funext fun i =>
      ContinuousMap.ext fun t => ?_))⟩
    change X.δ 0 (X.map (mkOfSucc i.castSucc).op s) = γ i t
    rw [hs, hconst (γ i) t, (hγ i).1]

/-- The face `d₀` of the degenerate edge `s₀ x` is `x`; so `s₀ : X₀ → X₁` is injective. -/
theorem δ_zero_σ_zero (x : X _⦋0⦌) : X.δ 0 (X.σ 0 x) = x := by
  have := ConcreteCategory.congr_hom (X.δ_comp_σ_self (n := 0) (i := 0)) x
  rwa [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at this

/-- Every 2-simplex `s` exhibits the class of its face `d₁ s` as a composite of the classes of
its faces `d₂ s` and `d₀ s`. -/
theorem composes_of_faces (s : X _⦋2⦌) {x y z : X _⦋0⦌} {a : X.MappingClasses x y}
    {b : X.MappingClasses y z} {c : X.MappingClasses x z} (ha : X.IsClassOf (X.δ 2 s) a)
    (hb : X.IsClassOf (X.δ 0 s) b) (hc : X.IsClassOf (X.δ 1 s) c) : X.Composes a b c := by
  obtain ⟨h₂, rfl⟩ := ha
  obtain ⟨h₀, rfl⟩ := hb
  obtain ⟨h₁, rfl⟩ := hc
  refine ⟨s, ContinuousMap.toHomotopyPullback _ _ ⟨(X.δ 2 s, PUnit.unit), h₂⟩,
    ContinuousMap.toHomotopyPullback _ _ ⟨(X.δ 0 s, PUnit.unit), h₀⟩,
    ContinuousMap.toHomotopyPullback _ _ ⟨(X.δ 1 s, PUnit.unit), h₁⟩, rfl, rfl, rfl,
    fun _ => ⟨?_, ?_, ?_⟩, rfl, rfl, rfl⟩
  · exact (congrArg (fun w : X _⦋0⦌ × X _⦋0⦌ => w.1) h₂).trans
      (congrArg (fun w : X _⦋0⦌ × X _⦋0⦌ => w.1) h₁).symm
  · exact (congrArg (fun w : X _⦋0⦌ × X _⦋0⦌ => w.2) h₂).trans
      (congrArg (fun w : X _⦋0⦌ × X _⦋0⦌ => w.1) h₀).symm
  · exact (congrArg (fun w : X _⦋0⦌ × X _⦋0⦌ => w.2) h₀).trans
      (congrArg (fun w : X _⦋0⦌ × X _⦋0⦌ => w.2) h₁).symm

/-- **Identities are invertible.**  In every simplicial space the degenerate edge `s₀ x` of a
point `x` is invertible: it is its own inverse, the composites being given by the doubly
degenerate 2-simplex `s₀ s₀ x`. -/
theorem isInvertible_σ (x : X _⦋0⦌) : X.IsInvertible (X.σ 0 x) := by
  have app : ∀ {A B : TopCat.{u}} {f : A ⟶ B} {g : B ⟶ A}, f ≫ g = 𝟙 A → ∀ a : A, g (f a) = a :=
    fun h a => by
      have := ConcreteCategory.congr_hom h a
      rwa [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at this
  have d₀ : X.δ 0 (X.σ 0 x) = x := X.δ_zero_σ_zero x
  have d₁ : X.δ 1 (X.σ 0 x) = x := app (X.δ_comp_σ_succ (n := 0) (i := 0)) x
  have f₀ : X.δ 0 (X.σ 0 (X.σ 0 x)) = X.σ 0 x := app (X.δ_comp_σ_self (n := 1) (i := 0)) _
  have f₁ : X.δ 1 (X.σ 0 (X.σ 0 x)) = X.σ 0 x := app (X.δ_comp_σ_succ (n := 1) (i := 0)) _
  have f₂ : X.δ 2 (X.σ 0 (X.σ 0 x)) = X.σ 0 x := by
    have := ConcreteCategory.congr_hom
      (X.δ_comp_σ_of_gt (n := 0) (i := 1) (j := 0) (by decide)) (X.σ 0 x)
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, d₁] at this
    exact this
  have hx : (X.δ 1 (X.σ 0 x), X.δ 0 (X.σ 0 x)) = (x, x) := Prod.ext d₁ d₀
  have ha : X.IsClassOf (X.σ 0 x) (ZerothHomotopy.mk (ContinuousMap.toHomotopyPullback
      ((X.δ 1).hom.prodMk (X.δ 0).hom) (ContinuousMap.const PUnit (x, x))
      ⟨(X.σ 0 x, PUnit.unit), hx⟩)) := ⟨hx, rfl⟩
  have hc := X.composes_of_faces (X.σ 0 (X.σ 0 x)) (by rw [f₂]; exact ha) (by rw [f₀]; exact ha)
    (by rw [f₁]; exact ha)
  exact ⟨x, x, _, _, _, _, ha, ha, ha, hc, hc⟩

variable {X}

/-- **An invertible edge has a reverse edge.**  Let `X` be a simplicial space such that every
path of `X₀` is constant.  If the edge `f` is invertible, some edge runs from the target of `f`
to its source. -/
theorem exists_reverse_of_isInvertible (h₀ : ∀ a b : X _⦋0⦌, Joined a b → a = b) {f : X _⦋1⦌}
    (hf : X.IsInvertible f) : ∃ g : X _⦋1⦌, X.δ 1 g = X.δ 0 f ∧ X.δ 0 g = X.δ 1 f := by
  obtain ⟨x, y, a, b, -, -, ⟨hxy, -⟩, -, -, -, -⟩ := hf
  obtain ⟨q, -⟩ := Quotient.exists_rep b
  obtain ⟨⟨γ, g, u⟩, hγ₀, hγ₁⟩ := q
  have e₁ : (γ 0).1 = (γ 1).1 := h₀ _ _ ⟨⟨⟨fun t => (γ t).1, by fun_prop⟩, rfl, rfl⟩⟩
  have e₂ : (γ 0).2 = (γ 1).2 := h₀ _ _ ⟨⟨⟨fun t => (γ t).2, by fun_prop⟩, rfl, rfl⟩⟩
  rw [hγ₀, hγ₁] at e₁ e₂
  exact ⟨g, e₁.trans (congrArg (fun w : X _⦋0⦌ × X _⦋0⦌ => w.2) hxy).symm,
    e₂.trans (congrArg (fun w : X _⦋0⦌ × X _⦋0⦌ => w.1) hxy).symm⟩

/-- **Completeness without paths.**  Let `X` be a simplicial space such that every path of `X₁`
is constant.  If every invertible edge of `X` is degenerate, then `X` is complete: the map
`s₀` from `X₀` to the space of invertible edges is a bijection onto a space whose paths are
constant. -/
theorem isComplete_of_forall_joined_eq (h₁ : ∀ a b : X _⦋1⦌, Joined a b → a = b)
    (h : ∀ f : X _⦋1⦌, X.IsInvertible f → ∃ x : X _⦋0⦌, X.σ 0 x = f) : X.IsComplete := by
  refine ⟨fun x => X.isInvertible_σ x, DeltaGenerated.weakHomotopyEquivalences_of_bijective _
    (TopCat.eq_of_joined_toDeltaGenerated fun a b hab =>
      Subtype.ext (h₁ _ _ (hab.map continuous_subtype_val))) ⟨fun x y hxy => ?_, ?_⟩⟩
  · have hσ : X.σ 0 x = X.σ 0 y := congrArg Subtype.val hxy
    exact (X.δ_zero_σ_zero x).symm.trans ((congrArg (X.δ 0) hσ).trans (X.δ_zero_σ_zero y))
  · rintro ⟨f, hf⟩
    obtain ⟨x, rfl⟩ := h f hf
    exact ⟨x, rfl⟩

end CategoryTheory.SimplicialObject

namespace OrderHom

variable {P : Type*} [Preorder P] {m : ℕ}

/-- **Chains in the nerve of a preorder.**  Edges `e₀, …, eₘ` of the nerve of a preorder `P`,
monotone maps `[1] → P`, such that the target of each is the source of the next one, are the
consecutive edges of a monotone map `[m + 1] → P`. -/
theorem exists_chain (e : Fin (m + 1) → Fin 2 →o P)
    (h : ∀ i : Fin m, e i.castSucc 1 = e i.succ 0) :
    ∃ F : Fin (m + 2) →o P, ∀ i : Fin (m + 1), F i.castSucc = e i 0 ∧ F i.succ = e i 1 := by
  let F : Fin (m + 2) → P := Fin.cases (e 0 0) fun i => e i 1
  have hF : ∀ i : Fin (m + 1), F i.castSucc = e i 0 := fun i => by
    induction i using Fin.cases with
    | zero => rfl
    | succ k => exact h k
  have hmono : Monotone F := Fin.monotone_iff_le_succ.2 fun i => by
    rw [hF]
    exact (e i).monotone (by decide)
  exact ⟨⟨F, hmono⟩, fun i => ⟨hF i, rfl⟩⟩

/-- A monotone map `[m + 1] → P` is determined by its first value and the targets of its
consecutive edges. -/
theorem ext_of_chain {F G : Fin (m + 2) →o P} (h₀ : F 0 = G 0)
    (h : ∀ i : Fin (m + 1), F i.succ = G i.succ) : F = G :=
  OrderHom.ext _ _ (funext fun j => Fin.cases h₀ h j)

end OrderHom
