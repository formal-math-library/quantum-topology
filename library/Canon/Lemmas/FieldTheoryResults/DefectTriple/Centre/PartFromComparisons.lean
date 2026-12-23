/-
Actions without the pushforward from diagrams under the action of the unit.
-/
import Canon.Lemmas.HigherCat.Nerve
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.ActionSections
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.TrackExtension

/-!
# Final actions from final diagrams under the action of the unit

Under the action of the unit a diagram of actions is determined by its second copy without the
pushforward: every place moves down to one of these or to a given one, the first pair and its
pushforward to the module colour and the second pushforward to its pair, along coCartesian edges.
So a family of actions extends to one of diagrams under the action of the unit, prolonging a
given diagram at one parameter, and a final diagram restricts to a final action (Lurie, *Higher
topos theory*, 4.3.2.15).

## Main definitions and results

* `FieldTheoryResults.DefectTriple.Comparison.shrink`: the lower place.
* `FieldTheoryResults.DefectTriple.exists_comparisons_extension`: the extension of families.
* `FieldTheoryResults.DefectTriple.exists_isStronglyFinal_partActions_of_comparisons`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple

namespace ActionNode

instance : DecidablePred IsModule.{u} := fun a =>
  inferInstanceAs (Decidable ((a ≠ ((ActionSlot.pair : ActionSlot.{u}) : ActionNode.{u})) ∧
    a ≠ ((ActionSlot.pushed : ActionSlot.{u}) : ActionNode.{u})))

end ActionNode

namespace Comparison

/-- The place to which a place moves down. -/
def shrinkPlace : Comparison.{u} → Comparison.{u} := fun a => match a with
  | some (false, .pair) => none
  | some (false, .pushed) => none
  | some (true, .pushed) => some (true, .pair)
  | a => a

/-- Moving down is monotone. -/
def shrink : Comparison.{u} →o Comparison.{u} where
  toFun := shrinkPlace
  monotone' := fun a b h =>
    (by decide : ∀ a b : Comparison.{u}, a ≤ b → shrinkPlace a ≤ shrinkPlace b) a b h

/-- A place moves down. -/
theorem shrink_le : ∀ a : Comparison.{u}, shrink a ≤ a := by
  decide

/-- The transformation from the lower places to the places. -/
def shrinkUnit : shrink.{u}.monotone.functor ⟶ 𝟭 _ where
  app a := homOfLE (shrink_le a)
  naturality _ _ _ := Subsingleton.elim _ _

/-- The tracks from the lower places. -/
def shrinkTracks : nerve Comparison.{u} ⊗ Δ[1] ⟶ nerve Comparison.{u} :=
  HigherCat.nerveHomotopyMap shrinkUnit

/-- The places along the tracks. -/
theorem shrinkTracks_obj {d : SimplexCategoryᵒᵖ} (x : (nerve Comparison.{u}).obj d)
    (s : (Δ[1] : SSet.{u}).obj d) (i : Fin (d.unop.len + 1)) :
    (shrinkTracks.app d (x, s) : ComposableArrows Comparison.{u} d.unop.len).obj i =
        shrink ((x : ComposableArrows Comparison.{u} d.unop.len).obj i) ∨
      (shrinkTracks.app d (x, s) : ComposableArrows Comparison.{u} d.unop.len).obj i =
        (x : ComposableArrows Comparison.{u} d.unop.len).obj i := by
  change (HigherCat.natTransCylinder shrinkUnit.{u}).obj
      (SSet.stdSimplex.asOrderHom s i, (x : ComposableArrows Comparison.{u} d.unop.len).obj i) =
        _ ∨ (HigherCat.natTransCylinder shrinkUnit.{u}).obj
      (SSet.stdSimplex.asOrderHom s i, (x : ComposableArrows Comparison.{u} d.unop.len).obj i) = _
  generalize SSet.stdSimplex.asOrderHom s i = r
  fin_cases r
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The place among those without the pushforward, the pushforward going to the pair. -/
def toPartPlace : Comparison.{u} → ActionNode.Part.{u} := fun a => match a with
  | none => ActionNode.Part.colour
  | some (_, .pair) => ActionNode.Part.pair
  | some (_, .pushed) => ActionNode.Part.pair
  | some (_, .projected) => ActionNode.Part.projected
  | some (_, .acted) => ⟨some ActionSlot.acted, nofun⟩

/-- The place in the shape of an action without the pushforward. -/
def toPart : Comparison.{u} →o ActionNode.Part.{u} where
  toFun := toPartPlace
  monotone' := fun a b h => (by decide :
    ∀ a b : Comparison.{u}, a ≤ b → (toPartPlace a).1 ≤ (toPartPlace b).1) a b h

/-- A place of an action is that of its copy. -/
theorem toPart_ofPart : ∀ a : ActionNode.Part.{u}, toPart (ofPart a) = a := by
  rintro ⟨_ | s, h⟩
  · rfl
  · cases s
    all_goals first | rfl | exact absurd rfl h

/-- The place in the shape of an action of a place of an action is itself. -/
theorem forget_ofPart : ∀ a : ActionNode.Part.{u}, forget (ofPart a) = a.1 := by
  rintro ⟨_ | s, h⟩ <;> rfl

/-- The places of the second copy other than the pushforward, and the module colour. -/
def InPart (a : Comparison.{u}) : Prop :=
  ofPart (toPart a) = a

/-- The chains in the second copy without the pushforward. -/
abbrev partChains : (nerve Comparison.{u}).Subcomplex :=
  InfinityCat.fullSubcomplex _ {x | InPart (nerveEquiv x)}

/-- A place of the first copy or the module colour. -/
def IsFirst (a : Comparison.{u}) : Prop :=
  ∀ s, a ≠ second s

/-- Moving down keeps the first copy. -/
theorem shrink_isFirst : ∀ a : Comparison.{u}, IsFirst a → IsFirst (shrink a) := by
  unfold IsFirst
  decide

/-- The places of the module colour do not move. -/
theorem shrink_of_isModule :
    ∀ a : Comparison.{u}, (forget a).IsModule → shrink a = a := by
  decide

/-- The places of the second copy without the pushforward do not move. -/
theorem shrink_of_inPart : ∀ a : Comparison.{u}, InPart a → shrink a = a := by
  unfold InPart
  decide

/-- Chains through a lower place of the first copy which is not in the second one are of module
colours. -/
theorem isModule_of_le_of_not_inPart : ∀ a b : Comparison.{u}, a ≤ b ∨ b ≤ a →
    ¬ InPart (shrink a) → (forget (shrink b)).IsModule := by
  unfold InPart
  decide

/-- A place of both given parts is of the module colour. -/
theorem isModule_of_inPart_isFirst : ∀ a : Comparison.{u}, InPart a → IsFirst a →
    (forget a).IsModule := by
  unfold InPart IsFirst
  decide

/-- A place outside the fixed ones and the second copy without the pushforward, that is not of
the first copy, is the second pushforward. -/
theorem eq_pushed_of_not : ∀ a : Comparison.{u}, ¬ InPart a → ¬ IsFirst a →
    ¬ (forget a).IsModule → a = second .pushed := by
  unfold InPart IsFirst
  decide

/-- A chain is fixed when all its places are first, or all are of the module colour. -/
theorem mem_fixedChains {d : SimplexCategoryᵒᵖ} {x : (nerve Comparison.{u}).obj d}
    (h : (∀ i, IsFirst ((x : ComposableArrows Comparison.{u} d.unop.len).obj i)) ∨
      ∀ i, (forget ((x : ComposableArrows Comparison.{u} d.unop.len).obj i)).IsModule) :
    x ∈ fixedChains.obj d :=
  h.imp (fun h φ => h ((SimplexCategory.Hom.toOrderHom φ) 0))
    fun h φ => h ((SimplexCategory.Hom.toOrderHom φ) 0)

/-- The places of a fixed chain. -/
theorem of_mem_fixedChains {d : SimplexCategoryᵒᵖ} {x : (nerve Comparison.{u}).obj d}
    (h : x ∈ fixedChains.obj d) :
    (∀ i, IsFirst ((x : ComposableArrows Comparison.{u} d.unop.len).obj i)) ∨
      ∀ i, (forget ((x : ComposableArrows Comparison.{u} d.unop.len).obj i)).IsModule :=
  h.imp (fun h i => h (SimplexCategory.const ⦋0⦌ d.unop i))
    fun h i => h (SimplexCategory.const ⦋0⦌ d.unop i)

/-- A chain is in the second copy without the pushforward when its places are. -/
theorem mem_partChains {d : SimplexCategoryᵒᵖ} {x : (nerve Comparison.{u}).obj d}
    (h : ∀ i, InPart ((x : ComposableArrows Comparison.{u} d.unop.len).obj i)) :
    x ∈ partChains.obj d :=
  fun φ => h ((SimplexCategory.Hom.toOrderHom φ) 0)

/-- The places of a chain in the second copy without the pushforward. -/
theorem of_mem_partChains {d : SimplexCategoryᵒᵖ} {x : (nerve Comparison.{u}).obj d}
    (h : x ∈ partChains.obj d) (i : Fin (d.unop.len + 1)) :
    InPart ((x : ComposableArrows Comparison.{u} d.unop.len).obj i) :=
  h (SimplexCategory.const ⦋0⦌ d.unop i)

/-- Two chains of places with the same places are equal. -/
theorem chain_ext {X : Type u} [PartialOrder X] {d : SimplexCategoryᵒᵖ}
    {x y : (nerve X).obj d}
    (h : ∀ i, (x : ComposableArrows X d.unop.len).obj i =
      (y : ComposableArrows X d.unop.len).obj i) : x = y :=
  CategoryTheory.Functor.ext h fun _ _ _ => Subsingleton.elim _ _

/-- The tracks keep the fixed chains. -/
theorem shrinkTracks_mem_fixedChains {d : SimplexCategoryᵒᵖ}
    {x : (nerve Comparison.{u}).obj d} (hx : x ∈ fixedChains.obj d)
    (s : (Δ[1] : SSet.{u}).obj d) : shrinkTracks.app d (x, s) ∈ fixedChains.obj d := by
  refine mem_fixedChains ?_
  rcases of_mem_fixedChains hx with h | h
  · exact Or.inl fun i => (shrinkTracks_obj x s i).elim
      (fun e => e ▸ shrink_isFirst _ (h i)) fun e => e ▸ h i
  · exact Or.inr fun i => (shrinkTracks_obj x s i).elim
      (fun e => e ▸ (shrink_of_isModule _ (h i)).symm ▸ h i) fun e => e ▸ h i

/-- The tracks keep the chains in the second copy without the pushforward. -/
theorem shrinkTracks_mem_partChains {d : SimplexCategoryᵒᵖ}
    {x : (nerve Comparison.{u}).obj d} (hx : x ∈ partChains.obj d)
    (s : (Δ[1] : SSet.{u}).obj d) : shrinkTracks.app d (x, s) ∈ partChains.obj d :=
  mem_partChains fun i => (shrinkTracks_obj x s i).elim
    (fun e => e ▸ (shrink_of_inPart _ (of_mem_partChains hx i)).symm ▸ of_mem_partChains hx i)
    fun e => e ▸ of_mem_partChains hx i

/-- The lower chains are given ones. -/
theorem shrink_mem_given {d : SimplexCategoryᵒᵖ} (x : (nerve Comparison.{u}).obj d) :
    (nerveMap shrink.monotone.functor).app d x ∈ (fixedChains ⊔ partChains).obj d := by
  by_cases h : ∀ i, InPart (shrink ((x : ComposableArrows Comparison.{u} d.unop.len).obj i))
  · exact Or.inr (mem_partChains h)
  · obtain ⟨j, hj⟩ := not_forall.1 h
    refine Or.inl (mem_fixedChains (Or.inr fun i => ?_))
    refine isModule_of_le_of_not_inPart _ _ ?_ hj
    rcases le_total j i with e | e
    · exact Or.inl (leOfHom ((x : ComposableArrows Comparison.{u} d.unop.len).map (homOfLE e)))
    · exact Or.inr (leOfHom ((x : ComposableArrows Comparison.{u} d.unop.len).map (homOfLE e)))

/-- The track at a place is the edge from its lower place. -/
theorem shrinkTracks_σ (x : (nerve Comparison.{u}) _⦋0⦌) :
    shrinkTracks.app (op ⦋1⦌)
        ((nerve Comparison.{u}).σ 0 x, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) =
      edgeOfLE (shrink_le (nerveEquiv x)) := by
  refine chain_ext fun i => ?_
  fin_cases i <;> rfl

end Comparison

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} {Alg : Set (V _⦋0⦌)} {b : V _⦋0⦌}
  {F₀ : nerve ActionNode.{u} ⟶ V}

open Comparison

/-- **Families of actions extend to families of diagrams under the action of the unit**, a
diagram at one parameter being kept. -/
theorem exists_comparisons_extension (hq : IsCoCartesianFibration q) (hF₀ : IsUnitAction q b F₀)
    {T : SSet.{u}} (pt : T _⦋0⦌) (Z : nerve Comparison.{u} ⟶ V) (hZq : Z ≫ q = Comparison.index)
    (hZF : fixedChains.ι ≫ Z = fixedChains.ι ≫ nerveMap forget.monotone.functor ≫ F₀)
    (hZpush : IsCoCartesianEdge q (Z.app _ (edgeOfLE Comparison.pair_le_pushed)))
    (f : nerve ActionNode.Part.{u} ⊗ T ⟶ V) (hfq : f ≫ q = fst _ _ ≫ partIndex)
    (hfb : partModules.ι ▷ T ≫ f = fst _ _ ≫ SSet.const b)
    (hfP : ∀ t, IsPartAction q Alg (lift (𝟙 _) (SSet.const t) ≫ f))
    (hfZ : lift (𝟙 _) (SSet.const pt) ≫ f = nerveMap ofPart.monotone.functor ≫ Z) :
    ∃ g : nerve Comparison.{u} ⊗ T ⟶ V, g ≫ q = fst _ _ ≫ Comparison.index ∧
      fixedChains.ι ▷ T ≫ g = fst _ _ ≫ fixedChains.ι ≫ nerveMap forget.monotone.functor ≫ F₀ ∧
      (∀ t, IsComparison q Alg (lift (𝟙 _) (SSet.const t) ≫ g)) ∧
      nerveMap ofPart.monotone.functor ▷ T ≫ g = f ∧
      lift (𝟙 _) (SSet.const pt) ≫ g = Z := by
  have := hq.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  let C : SSet.{u} := nerve Comparison.{u}
  let F : C ⟶ V := nerveMap forget.monotone.functor ≫ F₀
  let pr : C ⟶ nerve ActionNode.Part.{u} := nerveMap toPart.monotone.functor
  let P : (C ⊗ T).Subcomplex := fixedChains.preimage (fst _ _)
  let Q : (C ⊗ T).Subcomplex := partChains.preimage (fst _ _)
  let R : (C ⊗ T).Subcomplex := (Subcomplex.ofSimplex pt).preimage (snd _ _)
  have hsection : ∀ {d : SimplexCategoryᵒᵖ} (x : C.obj d), x ∈ partChains.obj d →
      (nerveMap ofPart.monotone.functor).app d (pr.app d x) = x := fun {d} x hx =>
    Comparison.chain_ext fun i => of_mem_partChains hx i
  have hmoduleF : ∀ {d : SimplexCategoryᵒᵖ} (x : C.obj d),
      (∀ i, (forget ((x : ComposableArrows Comparison.{u} d.unop.len).obj i)).IsModule) →
        F.app d x = (SSet.const b : C ⟶ V).app d x := fun {d} x hx =>
    (congrArg (fun φ => φ.app d (⟨(nerveMap forget.monotone.functor).app d x,
      fun φ => hx ((SimplexCategory.Hom.toOrderHom φ) 0)⟩ :
        (ActionNode.moduleChains.{u} : SSet.{u}).obj d)) hF₀.module :)
  obtain ⟨k₀, hk₁, hk₂⟩ := exists_desc_sup P Q (P.ι ≫ fst _ _ ≫ F)
    (Q.ι ≫ pr ▷ T ≫ f) (fun d x hP hQ => by
      obtain ⟨x, τ⟩ := x
      have hm : ∀ i, (forget ((x : ComposableArrows Comparison.{u} d.unop.len).obj i)).IsModule :=
        (of_mem_fixedChains hP).elim
          (fun h i => isModule_of_inPart_isFirst _ (of_mem_partChains hQ i) (h i)) id
      refine (hmoduleF x hm).trans ?_
      have hp : pr.app d x ∈ partModules.obj d := fun φ => by
        refine (congrArg (fun a : ActionNode.{u} => a.IsModule) ?_).mpr
          (hm ((SimplexCategory.Hom.toOrderHom φ) 0))
        exact (Comparison.forget_ofPart _).symm.trans
          (congrArg Comparison.forget (of_mem_partChains hQ ((SimplexCategory.Hom.toOrderHom φ) 0)))
      exact (congrArg (fun φ => φ.app d ((⟨pr.app d x, hp⟩ :
        (partModules.{u} : SSet.{u}).obj d), τ)) hfb).symm)
  obtain ⟨k, hk, hk₃⟩ := exists_desc_sup (P ⊔ Q) R k₀ (R.ι ≫ fst _ _ ≫ Z) (fun d x hPQ hR => by
      obtain ⟨x, τ⟩ := x
      rcases id hPQ with hP | hQ
      · exact (hk₁ d (x, τ) hP).trans
          (congrArg (fun φ => φ.app d (⟨x, hP⟩ : (fixedChains.{u} : SSet.{u}).obj d)) hZF).symm
      · refine (hk₂ d (x, τ) hQ).trans ?_
        obtain ⟨φ, rfl⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hR
        refine Eq.trans ?_ ((congrArg (fun ψ => ψ.app d (pr.app d x)) hfZ).trans
          (congrArg (Z.app d) (hsection x hQ)))
        exact congrArg (fun v => f.app d (pr.app d x, v))
          (congrArg (fun θ => T.map θ pt) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))))
  let U : (C ⊗ T).Subcomplex := (P ⊔ Q) ⊔ R
  have hP' : ∀ d (x : C.obj d) (τ : T.obj d) (h : x ∈ fixedChains.obj d),
      k.app d ⟨(x, τ), Or.inl (Or.inl h)⟩ = F.app d x := fun d x τ h =>
    (hk d (x, τ) (Or.inl h)).trans (hk₁ d (x, τ) h)
  have hQ' : ∀ d (x : C.obj d) (τ : T.obj d) (h : x ∈ partChains.obj d),
      k.app d ⟨(x, τ), Or.inl (Or.inr h)⟩ = f.app d (pr.app d x, τ) := fun d x τ h =>
    (hk d (x, τ) (Or.inr h)).trans (hk₂ d (x, τ) h)
  have hR' : ∀ d (x : C.obj d) (τ : T.obj d) (h : τ ∈ (Subcomplex.ofSimplex pt).obj d),
      k.app d ⟨(x, τ), Or.inr h⟩ = Z.app d x := fun d x τ h => hk₃ d (x, τ) h
  let H : (C ⊗ T) ⊗ Δ[1] ⟶ C ⊗ T :=
    lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ shrinkTracks) (fst _ _ ≫ snd _ _)
  have hkeep : Subcomplex.range (U.ι ▷ Δ[1] ≫ H) ≤ U := by
    rintro d _ ⟨⟨⟨⟨x, τ⟩, hx⟩, s⟩, rfl⟩
    rcases hx with (h | h) | h
    · exact Or.inl (Or.inl (shrinkTracks_mem_fixedChains h s))
    · exact Or.inl (Or.inr (shrinkTracks_mem_partChains h s))
    · exact Or.inr h
  let r : C ⊗ T ⟶ (U : SSet.{u}) := Subcomplex.lift (nerveMap shrink.monotone.functor ▷ T) (by
    rintro d _ ⟨⟨x, τ⟩, rfl⟩
    exact Or.inl (shrink_mem_given x))
  have hkq : k ≫ q = U.ι ≫ fst _ _ ≫ Comparison.index := by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨⟨x, τ⟩, hx⟩ => ?_
    rcases id hx with (h | h) | h
    · exact (congrArg (q.app d) (hP' d x τ h)).trans
        (congrArg (fun φ => φ.app d ((nerveMap forget.monotone.functor).app d x)) hF₀.over)
    · refine (congrArg (q.app d) (hQ' d x τ h)).trans
        ((congrArg (fun φ => φ.app d (pr.app d x, τ)) hfq).trans ?_)
      exact congrArg (fun y => ActionNode.indexNerve.app d y) (Comparison.chain_ext fun i =>
        (Comparison.forget_ofPart _).symm.trans (congrArg Comparison.forget (of_mem_partChains h i))
          : (nerveMap ActionNode.Part.ι.monotone.functor).app d (pr.app d x) =
            (nerveMap Comparison.forget.monotone.functor).app d x)
    · exact (congrArg (q.app d) (hR' d x τ h)).trans (congrArg (fun φ => φ.app d x) hZq)
  -- the edges out of the lower places are coCartesian
  let H₀ : (U : SSet.{u}) ⊗ Δ[1] ⟶ (U : SSet.{u}) := Subcomplex.lift _ hkeep
  obtain ⟨a, haq, hak, hac⟩ := exists_extension_along_tracks hq (fst _ _ ≫ Comparison.index)
    U.ι r H H₀
    (by
      refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨x, τ⟩ => ?_
      refine Prod.ext ?_ rfl
      exact congrArg (fun φ => φ.app d x) (HigherCat.nerveHomotopyMap_ι₀ shrinkUnit.{u}))
    (by
      refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨x, τ⟩ => ?_
      refine Prod.ext ?_ rfl
      exact congrArg (fun φ => φ.app d x) (HigherCat.nerveHomotopyMap_ι₁ shrinkUnit.{u}))
    (Subcomplex.lift_ι _ _) k hkq (fun v => by
      obtain ⟨⟨x, τ⟩, hx⟩ := v
      refine (congrArg (IsCoCartesianEdge q) (component_eq_app_σ (H₀ ≫ k) _)).mpr ?_
      let l : C _⦋1⦌ := shrinkTracks.app _ (C.σ 0 x, SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
      have hl : (l, T.σ 0 τ) ∈ U.obj (op ⦋1⦌) := (H₀.app _ ((U : SSet.{u}).σ 0 ⟨(x, τ), hx⟩,
        SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))).2
      change IsCoCartesianEdge q (k.app (op ⦋1⦌) ⟨(l, T.σ 0 τ), hl⟩)
      rcases eq_or_ne (shrink (nerveEquiv x)) (nerveEquiv x) with e | e
      · have hl' : (⟨(l, T.σ 0 τ), hl⟩ : (U : SSet.{u}) _⦋1⦌) =
            (U : SSet.{u}).σ 0 ⟨(x, τ), hx⟩ := by
          refine Subtype.ext (Prod.ext ((shrinkTracks_σ x).trans ?_) rfl)
          refine Comparison.chain_ext fun i => ?_
          fin_cases i
          · exact e
          · rfl
        exact (congrArg (IsCoCartesianEdge q) ((congrArg (k.app (op ⦋1⦌)) hl').trans
          (σ_naturality_apply k 0 (⟨(x, τ), hx⟩ : (U : SSet.{u}) _⦋0⦌)))).mpr
            (isCoCartesianEdge_σ hq.1 _)
      · have hne : ¬ InPart (nerveEquiv x) := fun h => e (shrink_of_inPart _ h)
        have hnm : ¬ (forget (nerveEquiv x)).IsModule := fun h => e (shrink_of_isModule _ h)
        by_cases hfirst : IsFirst (nerveEquiv x)
        · have hlP : l ∈ fixedChains.obj (op ⦋1⦌) :=
            shrinkTracks_mem_fixedChains (mem_fixedChains (Or.inl fun i => by
              fin_cases i <;> exact hfirst)) _
          exact (congrArg (IsCoCartesianEdge q) (hP' _ l (T.σ 0 τ) hlP)).mpr
            (hF₀.coCartesian _)
        · have hx' : nerveEquiv x = second .pushed := eq_pushed_of_not _ hne hfirst hnm
          have hτ : τ ∈ (Subcomplex.ofSimplex pt).obj (op ⦋0⦌) := by
            rcases hx with (h | h) | h
            · rcases of_mem_fixedChains h with h' | h'
              · exact absurd (h' 0) hfirst
              · exact absurd (h' 0) hnm
            · exact absurd (of_mem_partChains h 0) hne
            · exact h
          refine (congrArg (IsCoCartesianEdge q) ((hR' _ l (T.σ 0 τ)
            ((Subcomplex.ofSimplex pt).map _ hτ)).trans (congrArg (fun y => Z.app (op ⦋1⦌) y)
              ((shrinkTracks_σ x).trans (Comparison.chain_ext fun i => ?_))))).mpr hZpush
          fin_cases i
          · exact congrArg shrink hx'
          · exact hx')
  have hpart : ∀ {d : SimplexCategoryᵒᵖ} (y : (nerve ActionNode.Part.{u}).obj d),
      (nerveMap ofPart.monotone.functor).app d y ∈ partChains.obj d := fun {d} y =>
    mem_partChains fun i => congrArg ofPart (toPart_ofPart _)
  have hga : nerveMap ofPart.monotone.functor ▷ T ≫ a = f := by
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨y, τ⟩ => ?_
    refine (congrArg (fun φ => φ.app d ((⟨((nerveMap ofPart.monotone.functor).app d y, τ),
      Or.inl (Or.inr (hpart y))⟩ : (U : SSet.{u}).obj d))) hak).trans
        ((hQ' d _ τ (hpart y)).trans ?_)
    exact congrArg (fun v => f.app d (v, τ)) (Comparison.chain_ext fun i => toPart_ofPart _)
  refine ⟨a, haq, ?_, fun t => ⟨?_, ?_, ?_⟩, hga, ?_⟩
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨⟨x, hx⟩, τ⟩ => ?_
    exact (congrArg (fun φ => φ.app d ((⟨(x, τ), Or.inl (Or.inl hx)⟩ : (U : SSet.{u}).obj d)))
      hak).trans (hP' d x τ hx)
  · have h := (hfP t).1
    rw [← hga] at h
    refine (congrArg (IsCoCartesianEdge q) ?_).mp h
    refine congrArg (a.app (op ⦋1⦌)) (Prod.ext (Comparison.chain_ext fun i => ?_) rfl)
    fin_cases i <;> rfl
  · let e : C _⦋1⦌ := edgeOfLE Comparison.pair_le_pushed
    refine (congrArg (IsCoCartesianEdge q) ?_).mp (hac (e, T.σ 0 t)
      ((congrArg (IsCoCartesianEdge q) ?_).mpr
        (isCoCartesianEdge_σ hq.1 (k.app _ (r.app (op ⦋0⦌)
          (nerveEquiv.symm (second .pair), t))))))
    · exact congrArg (fun v => a.app (op ⦋1⦌) (e, v)) (const_app_one (A := C) t e).symm
    · refine Eq.trans ?_ (σ_naturality_apply k 0 _)
      refine congrArg (k.app (op ⦋1⦌)) (Subtype.ext (Prod.ext (Comparison.chain_ext fun i => ?_)
        rfl))
      fin_cases i <;> rfl
  · have h := (hfP t).2
    rw [← hga] at h
    refine (congrArg (PushesInto q Alg) ?_).mp h
    exact congrArg (a.app (op ⦋0⦌)) (Prod.ext (Comparison.chain_ext fun i => rfl) rfl)
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
    have hpt : (SSet.const pt : C ⟶ T).app d x ∈ (Subcomplex.ofSimplex pt).obj d :=
      (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.const d.unop ⦋0⦌ 0, rfl⟩
    exact (congrArg (fun φ => φ.app d ((⟨(x, (SSet.const pt : C ⟶ T).app d x), Or.inr hpt⟩ :
      (U : SSet.{u}).obj d))) hak).trans (hR' d x _ hpt)

/-- **A final diagram under the action of the unit restricts to a final action.** -/
theorem exists_isStronglyFinal_partActions_of_comparisons (hq : IsCoCartesianFibration q)
    (hF₀ : IsUnitAction q b F₀)
    (h : ∃ z : (comparisons q Alg F₀ : SSet.{u}) _⦋0⦌, IsStronglyFinal z) :
    ∃ z : (partActions q Alg b : SSet.{u}) _⦋0⦌, IsStronglyFinal z := by
  obtain ⟨z, hz⟩ := h
  let Y := comparisons q Alg F₀
  let X := partActions q Alg b
  let j : nerve ActionNode.Part.{u} ⟶ nerve Comparison.{u} :=
    nerveMap ofPart.monotone.functor
  have hover : uncurry Y.ι ≫ q = fst _ _ ≫ Comparison.index := uncurry_relativeSections_comp
  have hrestr : Subcomplex.range (curry (j ▷ _ ≫ uncurry Y.ι)) ≤ X := by
    refine range_curry_le_relativeSections _ ?_ ?_ fun y => ⟨?_, ?_⟩
    · rw [Category.assoc, hover, whiskerRight_fst_assoc]
      refine congrArg (fst _ _ ≫ ·) (SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
      exact congrArg (fun y => ActionNode.indexNerve.app d y)
        (Comparison.chain_ext fun i => Comparison.forget_ofPart _ :
          (nerveMap Comparison.forget.monotone.functor).app d (j.app d x) =
            (nerveMap ActionNode.Part.ι.monotone.functor).app d x)
    · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨⟨x, hx⟩, y⟩ => ?_
      have hj : j.app d x ∈ fixedChains.obj d := mem_fixedChains (Or.inr fun i =>
        (congrArg (fun a : ActionNode.{u} => a.IsModule)
          (Comparison.forget_ofPart _)).mpr
            (hx (SimplexCategory.const ⦋0⦌ d.unop i)))
      refine (congrArg (fun φ => φ.app d ((⟨j.app d x, hj⟩ :
        (fixedChains.{u} : SSet.{u}).obj d), y))
          (whiskerRight_uncurry_relativeSections (q := q) (v := Comparison.index)
            (P := IsComparison q Alg) (m := fixedChains.{u}.ι)
            (B := fixedChains.ι ≫ nerveMap forget.monotone.functor ≫ F₀))).trans ?_
      have hm : (nerveMap forget.monotone.functor).app d (j.app d x) ∈
          ActionNode.moduleChains.obj d := fun φ =>
        (congrArg (fun a : ActionNode.{u} => a.IsModule) (Comparison.forget_ofPart _)).mpr (hx φ)
      exact (congrArg (fun φ => φ.app d
        (⟨_, hm⟩ : (ActionNode.moduleChains.{u} : SSet.{u}).obj d)) hF₀.module :)
    · refine (congrArg (IsCoCartesianEdge q) ?_).mp (relativeSections_vertex y).1.1
      refine congrArg ((uncurry Y.ι).app (op ⦋1⦌)) (Prod.ext (Comparison.chain_ext fun i => ?_) rfl)
      fin_cases i <;> rfl
    · refine (congrArg (PushesInto q Alg) ?_).mp (relativeSections_vertex y).1.2.2
      exact congrArg ((uncurry Y.ι).app (op ⦋0⦌)) (Prod.ext (Comparison.chain_ext fun i => rfl) rfl)
  let r : (Y : SSet.{u}) ⟶ (X : SSet.{u}) := Subcomplex.lift _ hrestr
  have hr : ∀ {T : SSet.{u}} (φ : T ⟶ (Y : SSet.{u})),
      uncurry (φ ≫ r ≫ X.ι) = j ▷ T ≫ uncurry (φ ≫ Y.ι) := fun {T} φ => by
    rw [Subcomplex.lift_ι, uncurry_natural_left, uncurry_curry, uncurry_natural_left,
      whisker_exchange_assoc]
  refine ⟨r.app _ z, fun n σ hσ => ?_⟩
  let pt : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ := boundaryVertex n (Fin.last (n + 1))
  let Z := lift (𝟙 _) (SSet.const z) ≫ uncurry Y.ι
  let f := uncurry (σ ≫ X.ι)
  have hat : ∀ t, lift (𝟙 _) (SSet.const t) ≫ f =
      lift (𝟙 _) (SSet.const (σ.app _ t)) ≫ uncurry X.ι := fun t => by
    simp only [f]
    rw [uncurry_natural_left, lift_whiskerLeft_assoc, const_comp]
  obtain ⟨g, hgq, hgF, hgP, hgf, hgZ⟩ := exists_comparisons_extension (Alg := Alg) hq hF₀ pt Z
    (relativeSections_vertex z).2
    (by
      have e : fixedChains.{u}.ι ≫ lift (𝟙 _) (SSet.const z) =
          lift (𝟙 _) (SSet.const z) ≫ fixedChains.{u}.ι ▷ _ := by
        ext d x <;> rfl
      simp only [Z]
      rw [reassoc_of% e, whiskerRight_uncurry_relativeSections, lift_fst_assoc, Category.id_comp])
    (relativeSections_vertex z).1.2.1 f
    (by
      simp only [f]
      rw [uncurry_natural_left, Category.assoc, uncurry_relativeSections_comp,
        whiskerLeft_fst_assoc])
    (by
      simp only [f]
      rw [uncurry_natural_left, ← whisker_exchange_assoc, whiskerRight_uncurry_relativeSections,
        whiskerLeft_fst_assoc])
    (fun t => by rw [hat]; exact (relativeSections_vertex (σ.app _ t)).1)
    (by
      rw [hat, hσ]
      have := hr (SSet.yonedaEquiv.symm z)
      ext d x
      exact (congrArg (fun φ => φ.app d (x, (stdSimplex.isTerminalObj₀.from _).app d x)) this :))
  let l : (∂Δ[n + 1] : SSet.{u}) ⟶ (Y : SSet.{u}) :=
    Subcomplex.lift (curry g) (range_curry_le_relativeSections g hgq hgF hgP)
  have hl : l ≫ r = σ := (cancel_mono X.ι).1 (uncurry_injective (by
    rw [Category.assoc, hr l, Subcomplex.lift_ι, uncurry_curry]
    exact hgf))
  have hlz : l.app _ pt = z := Subtype.ext ((homVertexEquiv _ V).symm.injective (by
    refine (homVertexEquiv_symm_app_eq_lift_comp_uncurry (curry g) pt).trans (Eq.trans ?_
      (homVertexEquiv_symm_app_eq_lift_comp_uncurry Y.ι z).symm)
    rw [uncurry_curry, hgZ]))
  obtain ⟨τ, hτ⟩ := hz n l hlz
  exact ⟨τ ≫ r, by rw [reassoc_of% hτ, hl]⟩

end FieldTheoryResults.DefectTriple

end
