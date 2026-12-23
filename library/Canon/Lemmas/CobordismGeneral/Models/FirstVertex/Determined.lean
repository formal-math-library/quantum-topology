import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton

/-!
# Contravariant functors of simplicial sets determined by their values on simplices

A contravariant functor `P` from simplicial sets to simplicial sets is determined by simplices when
an element of `P X` is the same as a compatible family of elements of the `P Δ[m]`, one for each
simplex of `X`. Then the maps `K ⟶ P X` are the maps from `X` to the probe `K ⟶ P Δ[•]`. So for a
natural transformation `η : P ⟶ Q` of two such functors all the components are trivial fibrations
as soon as, for every `n`, the map `P Δ[n] ⟶ P ∂Δ[n] ×_{Q ∂Δ[n]} Q Δ[n]` lifts boundaries once
`η` at `∂Δ[n]` does.

## Main definitions and results

* `CobordismGeneral.Determined.IsDetermined P`
* `CobordismGeneral.Determined.rlp_app`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet HomotopicalAlgebra

namespace CobordismGeneral.Determined

variable {P Q : SSet.{u}ᵒᵖ ⥤ SSet.{u}}

/-- A functor is determined by simplices when its value at `X` consists of the compatible
families of values at the simplices of `X`. -/
def IsDetermined (P : SSet.{u}ᵒᵖ ⥤ SSet.{u}) : Prop :=
  ∀ (X : SSet.{u}) (l : SimplexCategoryᵒᵖ)
    (φ : ∀ {m : SimplexCategory}, X.obj (op m) → (P.obj (op (stdSimplex.obj m))).obj l),
    (∀ {m m' : SimplexCategory} (θ : m' ⟶ m) (s : X.obj (op m)),
      φ (X.map θ.op s) = (P.map (stdSimplex.map θ).op).app l (φ s)) →
    ∃! x : (P.obj (op X)).obj l, ∀ (m : SimplexCategory) (s : X.obj (op m)),
      (P.map (SSet.yonedaEquiv.symm s : stdSimplex.obj m ⟶ X).op).app l x = φ s

/-- The probe: its simplices of dimension `m` are the maps from `K` to `P Δ[m]`. -/
abbrev probe (P : SSet.{u}ᵒᵖ ⥤ SSet.{u}) (K : SSet.{u}) : SSet.{u} :=
  (SSet.stdSimplex.{u}).op ⋙ P ⋙ coyoneda.obj (op K)

/-- The map to the probe of a map into the value of the functor. -/
def toProbe {K X : SSet.{u}} (f : K ⟶ P.obj (op X)) : X ⟶ probe P K where
  app m := ↾fun s => f ≫ P.map (SSet.yonedaEquiv.symm s : stdSimplex.obj m.unop ⟶ X).op
  naturality m m' θ := by
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    change f ≫ P.map _ = (f ≫ P.map _) ≫ P.map (stdSimplex.map θ.unop).op
    rw [Category.assoc, ← P.map_comp, ← op_comp]
    refine congrArg (fun t => f ≫ P.map (Quiver.Hom.op t)) ?_
    exact (SSet.yonedaEquiv_symm_naturality_left θ.unop s).symm

/-- Maps into the value at `X` of a determined functor are maps from `X` to the probe. -/
theorem toProbe_bijective (hP : IsDetermined P) (K X : SSet.{u}) :
    Function.Bijective (toProbe (P := P) (K := K) (X := X)) := by
  have nat : ∀ (ψ : X ⟶ probe P K) {l : SimplexCategoryᵒᵖ} (a : K.obj l)
      {m m' : SimplexCategory} (θ : m' ⟶ m) (s : X.obj (op m)),
      (ψ.app (op m') (X.map θ.op s)).app l a =
        (P.map (stdSimplex.map θ).op).app l ((ψ.app (op m) s).app l a) :=
    fun ψ {l} a {m m'} θ s => by
    rw [NatTrans.naturality_apply ψ θ.op s]
    rfl
  refine ⟨fun f g hfg => SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun a => ?_,
    fun ψ => ?_⟩
  · obtain ⟨x, -, hx⟩ := hP X l (fun {m} s => ((toProbe g).app (op m) s).app l a)
      (fun θ s => nat _ a θ s)
    have hf : f.app l a = x := hx _ fun m s =>
      congrArg (fun ψ : X ⟶ probe P K => (ψ.app (op m) s).app l a) hfg
    exact hf.trans (hx _ fun _ _ => rfl).symm
  · let F : ∀ (l : SimplexCategoryᵒᵖ) (a : K.obj l), (P.obj (op X)).obj l := fun l a =>
      (hP X l (fun {m} s => (ψ.app (op m) s).app l a) (fun θ s => nat ψ a θ s)).exists.choose
    have hF : ∀ (l : SimplexCategoryᵒᵖ) (a : K.obj l) (m : SimplexCategory) (s : X.obj (op m)),
        (P.map (SSet.yonedaEquiv.symm s : stdSimplex.obj m ⟶ X).op).app l (F l a) =
          (ψ.app (op m) s).app l a := fun l a =>
      (hP X l (fun {m} s => (ψ.app (op m) s).app l a)
        (fun θ s => nat ψ a θ s)).exists.choose_spec
    refine ⟨{ app := fun l => ↾F l
              naturality := fun l l' g => ConcreteCategory.hom_ext _ _ fun a => ?_ }, ?_⟩
    · refine (hP X l' (fun {m} s => (ψ.app (op m) s).app l' (K.map g a))
        (fun θ s => nat ψ (K.map g a) θ s)).unique (hF l' (K.map g a)) fun m s => ?_
      refine (NatTrans.naturality_apply (P.map _) g (F l a)).trans ?_
      refine (congrArg _ (hF l a m s)).trans ?_
      exact (NatTrans.naturality_apply (F := K) (G := P.obj _) (ψ.app (op m) s) g a).symm
    · exact SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun s =>
        SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun a => hF l a m.unop s

/-- Restriction of parameters gives a map of probes. -/
def probeMap {K L : SSet.{u}} (j : K ⟶ L) : probe P L ⟶ probe P K :=
  Functor.whiskerLeft _ (Functor.whiskerLeft P (coyoneda.map j.op))

/-- A natural transformation gives a map of probes. -/
def probeApp (η : P ⟶ Q) (K : SSet.{u}) : probe P K ⟶ probe Q K :=
  Functor.whiskerLeft _ (Functor.whiskerRight η (coyoneda.obj (op K)))

/-- Restriction of parameters commutes with the probe of a map. -/
theorem toProbe_comp {K L X : SSet.{u}} (j : K ⟶ L) (f : L ⟶ P.obj (op X)) :
    toProbe (j ≫ f) = toProbe f ≫ probeMap j :=
  SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun s =>
    (show (j ≫ f) ≫ P.map (SSet.yonedaEquiv.symm s : stdSimplex.obj m.unop ⟶ X).op =
      j ≫ f ≫ P.map (SSet.yonedaEquiv.symm s : stdSimplex.obj m.unop ⟶ X).op
      from Category.assoc _ _ _)

/-- A natural transformation commutes with the probe of a map. -/
theorem toProbe_comp_app (η : P ⟶ Q) {K X : SSet.{u}} (f : K ⟶ P.obj (op X)) :
    toProbe (f ≫ η.app (op X)) = toProbe f ≫ probeApp η K := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun s => ?_
  change (f ≫ η.app _) ≫ Q.map _ = (f ≫ P.map _) ≫ η.app _
  rw [Category.assoc, Category.assoc, η.naturality]

/-- The probe of a map followed by restriction to `Y`. -/
theorem toProbe_naturality {K X Y : SSet.{u}} (i : Y ⟶ X) (f : K ⟶ P.obj (op X)) :
    toProbe (f ≫ P.map i.op) = i ≫ toProbe f := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun s => ?_
  change (f ≫ P.map _) ≫ P.map _ = f ≫ P.map _
  rw [Category.assoc, ← P.map_comp, ← op_comp, SSet.yonedaEquiv_symm_comp]
  exact rfl

variable (η : P ⟶ Q) (k : ℕ)

/-- The matching object of the probes at the boundary of `Δ[k]`. -/
noncomputable abbrev matching : SSet.{u} :=
  pullback (probeApp η (∂Δ[k] : SSet.{u})) (probeMap (P := Q) ∂Δ[k].ι)

/-- The comparison of the probe at `Δ[k]` with the matching object. -/
noncomputable def matchingMap : probe P Δ[k] ⟶ matching η k :=
  pullback.lift (probeMap ∂Δ[k].ι) (probeApp η Δ[k]) rfl

/-- The first projection of the comparison restricts parameters. -/
theorem matchingMap_fst : matchingMap η k ≫ pullback.fst _ _ = probeMap ∂Δ[k].ι :=
  pullback.lift_fst _ _ _

/-- The second projection of the comparison applies the transformation. -/
theorem matchingMap_snd : matchingMap η k ≫ pullback.snd _ _ = probeApp η Δ[k] :=
  pullback.lift_snd _ _ _

/-- The comparison lifts against `∅ ⟶ X` exactly when `η` at `X` lifts the boundary of `Δ[k]`,
and against a monomorphism `i` exactly when the map to the fibre product over `i` does. -/
theorem exists_lift_matchingMap (hP : IsDetermined P) (hQ : IsDetermined Q) {X : SSet.{u}}
    (a : (∂Δ[k] : SSet.{u}) ⟶ P.obj (op X)) (b : Δ[k] ⟶ Q.obj (op X))
    (w : a ≫ η.app (op X) = ∂Δ[k].ι ≫ b) :
    ∃ g : X ⟶ matching η k, g ≫ pullback.fst _ _ = toProbe a ∧ g ≫ pullback.snd _ _ = toProbe b ∧
      ∀ f : Δ[k] ⟶ P.obj (op X), (toProbe f ≫ matchingMap η k = g ↔
        ∂Δ[k].ι ≫ f = a ∧ f ≫ η.app (op X) = b) := by
  refine ⟨pullback.lift (toProbe a) (toProbe b) ?_, pullback.lift_fst _ _ _,
    pullback.lift_snd _ _ _, fun f => ⟨fun h => ?_, fun ⟨h₁, h₂⟩ => ?_⟩⟩
  · rw [← toProbe_comp_app, ← toProbe_comp, w]
  · refine ⟨(toProbe_bijective hP _ X).1 ?_, (toProbe_bijective hQ _ X).1 ?_⟩
    · rw [toProbe_comp]
      have := h =≫ pullback.fst _ _
      rwa [Category.assoc, pullback.lift_fst, matchingMap_fst] at this
    · rw [toProbe_comp_app]
      have := h =≫ pullback.snd _ _
      rwa [Category.assoc, pullback.lift_snd, matchingMap_snd] at this
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, matchingMap_fst, ← toProbe_comp, h₁]
    · rw [Category.assoc, pullback.lift_snd, matchingMap_snd, ← toProbe_comp_app,
        h₂]

/-- A map with the right lifting property against the boundaries of simplices of dimension less
than `n` lifts against the empty inclusion into a simplicial set of dimension less than `n`. -/
theorem exists_lift_of_dimension {L M : SSet.{u}} (p : L ⟶ M) {n : ℕ}
    (hp : ∀ d < n, HasLiftingProperty (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).ι p)
    (Y : SSet.{u}) [Y.HasDimensionLT n] (g : Y ⟶ M) : ∃ f : Y ⟶ L, f ≫ p = g := by
  let i := (⊥ : Y.Subcomplex).ι
  have key : ∀ d ≤ n, ∃ f : (skeletonOfMono i d : SSet.{u}) ⟶ L,
      f ≫ p = (skeletonOfMono i d).ι ≫ g := by
    intro d hd
    induction d with
    | zero =>
      have : skeletonOfMono i 0 = ⊥ := by
        rw [skeletonOfMono_zero]
        exact Subfunctor.range_ι _
      rw [this]
      exact ⟨SSet.Subcomplex.isInitialBot.to L, SSet.Subcomplex.isInitialBot.hom_ext _ _⟩
    | succ d ih =>
      obtain ⟨f, hf⟩ := ih (d.le_succ.trans hd)
      have := hp d hd
      have hl : HasLiftingProperty (relativeCellComplexOfMono.r i d) p := by
        have : (MorphismProperty.monomorphisms SSet.{u}) (⊥ : Y.Subcomplex).ι := inferInstance
        exact (relativeCellComplexOfMono.isPushout i d).hasLiftingProperty p
      have sq : CommSq f (relativeCellComplexOfMono.r i d) p ((skeletonOfMono i (d + 1)).ι ≫ g) :=
        ⟨by rw [hf, relativeCellComplexOfMono.r, ← Category.assoc, Subcomplex.homOfLE_ι]⟩
      exact ⟨sq.lift, sq.fac_right⟩
  obtain ⟨f, hf⟩ := key n le_rfl
  have htop : skeletonOfMono i n = ⊤ := by
    refine top_le_iff.1 (le_trans ?_ (skeleton_le_skeletonOfMono i n))
    rw [Subcomplex.le_iff_contains_nonDegenerate]
    intro d x
    exact fun _ => Y.mem_skeleton x.1 (dim_lt_of_nonDegenerate (X := Y) ⟨x.1, x.2⟩ n)
  refine ⟨Subcomplex.lift (𝟙 Y) (htop ▸ le_top) ≫ f, ?_⟩
  rw [Category.assoc, hf, ← Category.assoc, Subcomplex.lift_ι, Category.id_comp]

/-- **Trivial fibrations by simplices.** Let `η` be a natural transformation of functors
determined by simplices. Suppose that for each `n`, once `η` at `∂Δ[n]` lifts boundaries, a
boundary in `P Δ[n]` with compatible fillings in `Q Δ[n]` and in `P ∂Δ[n]` has a filling inducing
both. Then every component of `η` lifts boundaries. -/
theorem rlp_app (hP : IsDetermined P) (hQ : IsDetermined Q)
    (step : ∀ n : ℕ,
      (∀ k : ℕ, HasLiftingProperty (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι
        (η.app (op (∂Δ[n] : SSet.{u})))) →
      ∀ (k : ℕ) (a : (∂Δ[k] : SSet.{u}) ⟶ P.obj (op Δ[n])) (b : Δ[k] ⟶ Q.obj (op Δ[n]))
        (c : Δ[k] ⟶ P.obj (op (∂Δ[n] : SSet.{u}))),
        a ≫ η.app _ = ∂Δ[k].ι ≫ b → a ≫ P.map ∂Δ[n].ι.op = ∂Δ[k].ι ≫ c →
        b ≫ Q.map ∂Δ[n].ι.op = c ≫ η.app _ →
        ∃ f : Δ[k] ⟶ P.obj (op Δ[n]),
          ∂Δ[k].ι ≫ f = a ∧ f ≫ η.app _ = b ∧ f ≫ P.map ∂Δ[n].ι.op = c)
    (X : SSet.{u}) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (η.app (op X)) := by
  -- a lift against `∅ ⟶ X` of every comparison map gives lifts against boundaries at `X`
  have lifts : ∀ X : SSet.{u}, (∀ k (g : X ⟶ matching η k), ∃ f, f ≫ matchingMap η k = g) →
      ∀ k, HasLiftingProperty (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι (η.app (op X)) := by
    refine fun X hX k => ⟨fun {a b} sq => ?_⟩
    obtain ⟨g, -, -, hg⟩ := exists_lift_matchingMap η k hP hQ a b sq.w
    obtain ⟨ψ, hψ⟩ := hX k g
    obtain ⟨f, rfl⟩ := (toProbe_bijective hP _ X).2 ψ
    exact CommSq.HasLift.mk' ⟨f, ((hg f).1 hψ).1, ((hg f).1 hψ).2⟩
  have boundaries : ∀ n k,
      HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι (matchingMap η k) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro k
      refine ⟨fun {φ g} sq => ?_⟩
      obtain ⟨a, ha⟩ := (toProbe_bijective hP _ Δ[n]).2 (g ≫ pullback.fst _ _)
      obtain ⟨b, hb⟩ := (toProbe_bijective hQ _ Δ[n]).2 (g ≫ pullback.snd _ _)
      obtain ⟨c, hc⟩ := (toProbe_bijective hP _ (∂Δ[n] : SSet.{u})).2 φ
      have hw : φ ≫ matchingMap η k = ∂Δ[n].ι ≫ g := sq.w
      have w₁ : a ≫ η.app _ = ∂Δ[k].ι ≫ b := (toProbe_bijective hQ _ _).1 (by
        rw [toProbe_comp_app, ha, toProbe_comp, hb, Category.assoc, Category.assoc,
          pullback.condition])
      have w₂ : a ≫ P.map ∂Δ[n].ι.op = ∂Δ[k].ι ≫ c := (toProbe_bijective hP _ _).1 (by
        rw [toProbe_naturality, ha, toProbe_comp, hc, ← Category.assoc, ← hw, Category.assoc,
          matchingMap_fst])
      have w₃ : b ≫ Q.map ∂Δ[n].ι.op = c ≫ η.app _ := (toProbe_bijective hQ _ _).1 (by
        rw [toProbe_naturality, hb, toProbe_comp_app, hc, ← Category.assoc, ← hw, Category.assoc,
          matchingMap_snd])
      obtain ⟨f, h₁, h₂, h₃⟩ := step n
        (lifts _ fun k g => exists_lift_of_dimension _ (fun d hd => ih d hd k) _ g) k a b c w₁ w₂ w₃
      refine CommSq.HasLift.mk' ⟨toProbe f, ?_, pullback.hom_ext ?_ ?_⟩
      · rw [← toProbe_naturality, h₃, hc]
      · rw [Category.assoc, matchingMap_fst, ← toProbe_comp, h₁, ha]
      · rw [Category.assoc, matchingMap_snd, ← toProbe_comp_app, h₂, hb]
  have all : ∀ k, (MorphismProperty.monomorphisms SSet.{u}).rlp (matchingMap η k) := fun k => by
    rw [rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    exact boundaries n k
  have final : ∀ (X : SSet.{u}) (k : ℕ),
      HasLiftingProperty (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι (η.app (op X)) := by
    refine fun X => lifts X fun k g => ?_
    have := all k (⊥ : X.Subcomplex).ι (MorphismProperty.monomorphisms.infer_property _)
    have sq : CommSq (SSet.Subcomplex.isInitialBot.to (probe P Δ[k])) (⊥ : X.Subcomplex).ι
        (matchingMap η k) g := ⟨SSet.Subcomplex.isInitialBot.hom_ext _ _⟩
    exact ⟨sq.lift, sq.fac_right⟩
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨k⟩
  exact final _ k

end CobordismGeneral.Determined
