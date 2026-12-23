import Canon.Lemmas.DerivedGeometry.FlatDescent.SemilinearBaseChange
import Canon.Lemmas.DerivedGeometry.SupportConditions.FiniteDimension.Cartesian
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fin.VecNotation

/-!
# Cartesian modules from their transition maps along injections

Let modules be given on the nonempty finite sets over a functor of rings, with semilinear maps
along injective maps which are functorial and exhibit each value as extended from each point.  A
semilinear map out of such a value is determined by its composite with one vertex, and the map
prescribed at one vertex by an arbitrary map of sets is then right at every vertex: for the map of
a pair to a point the composite with the other vertex is idempotent, by the three point set, and
surjective.  So the data extends uniquely to a cartesian module over the nerve.

## Main definitions and results

* `DerivedGeometry.SupportConditions.InjectiveSystem U`: the data.
* `DerivedGeometry.SupportConditions.InjectiveSystem.nerveModule`: the module over the nerve,
  with `InjectiveSystem.valueEquiv` and `InjectiveSystem.valueEquiv_transition`.
* `DerivedGeometry.SupportConditions.InjectiveSystem.isCartesian_nerveModule`.
-/

open CategoryTheory Opposite FintypeCat

universe u

namespace LinearMap

variable {R S S' M N P : Type*} [CommRing R] [CommRing S] [CommRing S'] {ρ : R →+* S}
  {σ : S →+* S'} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] [AddCommGroup P]
  [Module S' P] {g : M →ₛₗ[ρ] N}

/-- Induction over a base change. -/
theorem IsSemilinearBaseChange.induction (hg : g.IsSemilinearBaseChange) {p : N → Prop} (x : N)
    (zero : p 0) (add : ∀ x y, p x → p y → p (x + y)) (smul : ∀ (s : S) m, p (s • g m)) : p x := by
  let := ρ.toAlgebra
  obtain ⟨z, rfl⟩ := ((isSemilinearBaseChange_iff g).1 hg).2 x
  induction z using TensorProduct.induction_on with
  | zero => rwa [map_zero]
  | tmul s m => exact smul s m
  | add x y hx hy => rw [map_add]; exact add _ _ hx hy

/-- Semilinear maps out of a base change which agree on the original module are equal. -/
theorem IsSemilinearBaseChange.semilinear_ext (hg : g.IsSemilinearBaseChange)
    {F F' : N →ₛₗ[σ] P} (h : ∀ m, F (g m) = F' (g m)) : F = F' :=
  LinearMap.ext fun x => hg.induction (p := fun x => F x = F' x) x (by simp)
    (fun x y hx hy => by simp [hx, hy]) fun s m => by rw [map_smulₛₗ, map_smulₛₗ, h]

/-- A map out of the original module which is semilinear along the composite extends to a base
change. -/
theorem IsSemilinearBaseChange.exists_extend (hg : g.IsSemilinearBaseChange) (k : M →+ P)
    (hk : ∀ r m, k (r • m) = σ (ρ r) • k m) : ∃ F : N →ₛₗ[σ] P, ∀ m, F (g m) = k m := by
  let := ρ.toAlgebra
  let e := AddEquiv.ofBijective g.tensorLift ((isSemilinearBaseChange_iff g).1 hg)
  let T : TensorProduct R S M →+ P := TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun s => AddMonoidHom.mk' (fun m => σ s • k m)
      fun a b => by rw [map_add, smul_add])
      fun s t => AddMonoidHom.ext fun m => by
        show σ (s + t) • k m = σ s • k m + σ t • k m
        rw [map_add, add_smul])
    fun r s m => by
      show σ (ρ r * s) • k m = σ s • k (r • m)
      rw [hk, smul_smul, ← map_mul, mul_comm]
  have he : ∀ (s : S) m, e.symm (s • g m) = s ⊗ₜ[R] m := fun s m =>
    e.symm_apply_eq.2 rfl
  refine ⟨{ toFun := T.comp e.symm.toAddMonoidHom
            map_add' := map_add _
            map_smul' := fun t x => ?_ }, fun m => ?_⟩
  · refine hg.induction (p := fun x => T (e.symm (t • x)) = σ t • T (e.symm x)) x ?_ ?_ ?_
    · simp
    · intro x y hx hy
      simp only [smul_add, map_add, hx, hy]
    · intro s m
      rw [smul_smul, he, he]
      show σ (t * s) • k m = σ t • σ s • k m
      rw [map_mul, mul_smul]
  · show T (e.symm (g m)) = k m
    rw [← one_smul S (g m), he]
    show σ 1 • k m = k m
    rw [map_one, one_smul]

end LinearMap

namespace DerivedGeometry.SupportConditions

/-- The point is not empty. -/
instance : Nonempty FintypeCat.point :=
  ⟨PUnit.unit⟩

/-- Modules on nonempty finite sets with transition maps along injections, extended from every
point. -/
structure InjectiveSystem (U : FintypeCat.{0} ⥤ CommRingCat.{u}) where
  /-- The module at a set. -/
  obj (S : FintypeCat.{0}) [Nonempty S] : ModuleCat.{u} (U.obj S)
  /-- The transition map along an injection. -/
  map {S T : FintypeCat.{0}} [Nonempty S] [Nonempty T] (φ : S ⟶ T) (hφ : Function.Injective φ) :
    obj S →ₛₗ[(U.map φ).hom] obj T
  /-- The transition maps compose. -/
  map_comp {S T R : FintypeCat.{0}} [Nonempty S] [Nonempty T] [Nonempty R] (φ : S ⟶ T) (ψ : T ⟶ R)
    (hφ : Function.Injective φ) (hψ : Function.Injective ψ) (hφψ : Function.Injective (φ ≫ ψ))
    (x : obj S) : map (φ ≫ ψ) hφψ x = map ψ hψ (map φ hφ x)
  /-- Each value is extended from each point. -/
  isBaseChange {S : FintypeCat.{0}} [Nonempty S] (s : S) :
    (map (vertex s) (Function.injective_of_subsingleton _)).IsSemilinearBaseChange

namespace InjectiveSystem

variable {U : FintypeCat.{0} ⥤ CommRingCat.{u}} (H : InjectiveSystem U)
  {S T R : FintypeCat.{0}} [Nonempty S] [Nonempty T] [Nonempty R]

/-- The transition map from a vertex. -/
noncomputable abbrev atVertex (s : S) : H.obj point →ₛₗ[(U.map (vertex s)).hom] H.obj S :=
  H.map (vertex s) (Function.injective_of_subsingleton _)

omit [Nonempty S] [Nonempty T] in
/-- A vertex followed by a map is a vertex. -/
theorem vertex_comp (φ : S ⟶ T) (s : S) : vertex s ≫ φ = vertex (φ s) :=
  FintypeCat.hom_ext _ _ fun _ => rfl

omit [Nonempty S] [Nonempty T] in
/-- The ring maps at vertices compose. -/
theorem map_vertex (φ : S ⟶ T) (s : S) (r : U.obj point) :
    U.map φ (U.map (vertex s) r) = U.map (vertex (φ s)) r := by
  rw [← vertex_comp φ s, U.map_comp]
  rfl

/-- Transition maps only depend on the map of sets. -/
theorem map_congr {φ φ' : S ⟶ T} (h : φ = φ') (hφ : Function.Injective φ)
    (hφ' : Function.Injective φ') (x : H.obj S) : H.map φ hφ x = H.map φ' hφ' x := by
  subst h
  rfl

/-- An injection takes vertices to vertices. -/
theorem map_atVertex (φ : S ⟶ T) (hφ : Function.Injective φ) (s : S) (m : H.obj point) :
    H.map φ hφ (H.atVertex s m) = H.atVertex (φ s) m :=
  (H.map_comp (vertex s) φ _ hφ (Function.injective_of_subsingleton _) m).symm.trans
    (H.map_congr (vertex_comp φ s) _ _ m)

/-- The vertex of the point gives the identity. -/
theorem atVertex_point (t : point) (m : H.obj point) : H.atVertex t m = m := by
  have hid : vertex t = 𝟙 point := FintypeCat.hom_ext _ _ fun _ => rfl
  have hU : ∀ r : U.obj point, U.map (vertex t) r = r := fun r => by
    rw [hid, U.map_id]
    rfl
  obtain ⟨m', rfl⟩ : ∃ m', H.atVertex t m' = m :=
    (H.isBaseChange t).induction (p := fun m => ∃ m', H.atVertex t m' = m) m ⟨0, map_zero _⟩
      (fun _ _ ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by rw [map_add, ha, hb]⟩)
      fun r x => ⟨r • x, by rw [map_smulₛₗ, hU]⟩
  exact H.map_atVertex (vertex t) (Function.injective_of_subsingleton _) t m'

/-- A semilinear map over a map of sets is right at a vertex. -/
def IsRightAt (φ : S ⟶ T) (F : H.obj S →ₛₗ[(U.map φ).hom] H.obj T) (s : S) : Prop :=
  ∀ m, F (H.atVertex s m) = H.atVertex (φ s) m

/-- Semilinear maps right at a common vertex agree. -/
theorem IsRightAt.eq {φ : S ⟶ T} {F F' : H.obj S →ₛₗ[(U.map φ).hom] H.obj T} {s : S}
    (h : H.IsRightAt φ F s) (h' : H.IsRightAt φ F' s) : F = F' :=
  (H.isBaseChange s).semilinear_ext fun m => (h m).trans (h' m).symm

/-- Some semilinear map is right at a given vertex. -/
theorem exists_isRightAt (φ : S ⟶ T) (s : S) :
    ∃ F : H.obj S →ₛₗ[(U.map φ).hom] H.obj T, H.IsRightAt φ F s :=
  (H.isBaseChange s).exists_extend (σ := (U.map φ).hom) (H.atVertex (φ s)).toAddMonoidHom
    fun r m => by
      show H.atVertex (φ s) (r • m) = U.map φ (U.map (vertex s) r) • H.atVertex (φ s) m
      rw [map_vertex, map_smulₛₗ]

/-- The map to the point. -/
abbrev toPoint (S : FintypeCat.{0}) : S ⟶ point :=
  homMk fun _ => PUnit.unit

/-- A pair of elements as a map of sets. -/
abbrev pairHom {n : ℕ} (i j : Fin n) : of (Fin 2) ⟶ of (Fin n) :=
  homMk ![i, j]

instance (n : ℕ) : Nonempty (of (Fin (n + 1))) :=
  ⟨(0 : Fin (n + 1))⟩

/-- The composite of a semilinear map over one map of sets with one over another. -/
def compMap {φ : S ⟶ T} {ψ : T ⟶ R} {χ : S ⟶ R} (h : φ ≫ ψ = χ)
    (F : H.obj S →ₛₗ[(U.map φ).hom] H.obj T) (G : H.obj T →ₛₗ[(U.map ψ).hom] H.obj R) :
    H.obj S →ₛₗ[(U.map χ).hom] H.obj R where
  toFun x := G (F x)
  map_add' x y := by rw [map_add, map_add]
  map_smul' r x := by
    rw [map_smulₛₗ, map_smulₛₗ]
    exact congrArg (· • G (F x))
      (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom ((U.map_comp φ ψ).symm.trans
        (congrArg U.map h))) r)

/-- For the map of a pair to a point, right at the first element is right at the second. -/
theorem apply_atVertex_one {c : H.obj (of (Fin 2)) →ₛₗ[(U.map (toPoint _)).hom] H.obj point}
    (hc : H.IsRightAt (toPoint (of (Fin 2))) c (0 : Fin 2)) (m : H.obj point) :
    c (H.atVertex (S := of (Fin 2)) (1 : Fin 2) m) = m := by
  have hU : ∀ r : U.obj point,
      U.map (toPoint (of (Fin 2))) (U.map (vertex (S := of (Fin 2)) (1 : Fin 2)) r) = r :=
    fun r => by
      rw [map_vertex]
      exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
        ((congrArg U.map (FintypeCat.hom_ext _ _ fun _ => rfl : _ = 𝟙 point)).trans
          (U.map_id _))) r
  let d : H.obj point →ₗ[U.obj point] H.obj point :=
    { toFun := fun m => c (H.atVertex (S := of (Fin 2)) (1 : Fin 2) m)
      map_add' := fun x y => by rw [map_add, map_add]
      map_smul' := fun r x => by
        rw [map_smulₛₗ, map_smulₛₗ]
        exact congrArg (· • _) (hU r) }
  have hc0 : ∀ m, c (H.atVertex (S := of (Fin 2)) (0 : Fin 2) m) = m := fun m =>
    (hc m).trans (H.atVertex_point _ m)
  obtain ⟨C, hC⟩ := H.exists_isRightAt (toPoint (of (Fin 3))) (0 : Fin 3)
  have hC0 : ∀ m, C (H.atVertex (S := of (Fin 3)) (0 : Fin 3) m) = m := fun m =>
    (hC m).trans (H.atVertex_point _ m)
  have hinj : ∀ i j : Fin 3, i ≠ j → Function.Injective (pairHom i j) := fun i j hij a b h => by
    revert h
    fin_cases a <;> fin_cases b <;> intro h <;>
      first | rfl | exact absurd h hij | exact absurd h hij.symm
  have hzero : ∀ (i : Fin 3) (hi : (0 : Fin 3) ≠ i) m,
      C (H.atVertex (S := of (Fin 3)) i m) = d m := fun i hi m => by
    have e : H.compMap (χ := toPoint (of (Fin 2))) (FintypeCat.hom_ext _ _ fun _ => rfl)
        (H.map (pairHom 0 i) (hinj 0 i hi)) C = c :=
      IsRightAt.eq H (s := (0 : Fin 2)) (fun m => (congrArg C (H.map_atVertex _ _ _ m)).trans
        ((hC0 m).trans (H.atVertex_point _ m).symm)) hc
    refine Eq.trans ?_ (DFunLike.congr_fun e (H.atVertex (S := of (Fin 2)) (1 : Fin 2) m))
    exact congrArg C (H.map_atVertex (pairHom 0 i) (hinj 0 i hi) (1 : Fin 2) m).symm
  have hidem : ∀ m, d (d m) = d m := fun m => by
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    let dc : H.obj (of (Fin 2)) →ₛₗ[(U.map (toPoint _)).hom] H.obj point :=
      { toFun := fun x => d (c x)
        map_add' := fun x y => by rw [map_add, map_add]
        map_smul' := fun r x => by rw [map_smulₛₗ, map_smul] }
    have e : H.compMap (χ := toPoint (of (Fin 2))) (FintypeCat.hom_ext _ _ fun _ => rfl)
        (H.map (pairHom 1 2) (hinj 1 2 h12)) C = dc :=
      (H.isBaseChange (S := of (Fin 2)) (0 : Fin 2)).semilinear_ext fun m =>
        (congrArg C (H.map_atVertex _ _ _ m)).trans
          ((hzero 1 (by decide) m).trans (congrArg d (hc0 m)).symm)
    have := DFunLike.congr_fun e (H.atVertex (S := of (Fin 2)) (1 : Fin 2) m)
    exact this.symm.trans ((congrArg C (H.map_atVertex _ _ _ m)).trans (hzero 2 (by decide) m))
  obtain ⟨m', hm'⟩ : ∃ m', d m' = c (H.atVertex (S := of (Fin 2)) (0 : Fin 2) m) :=
    (H.isBaseChange (S := of (Fin 2)) (1 : Fin 2)).induction
      (p := fun x => ∃ m', d m' = c x) _ ⟨0, by rw [map_zero, map_zero]⟩
      (fun _ _ ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by rw [map_add, map_add, ha, hb]⟩)
      fun r x => ⟨U.map (toPoint (of (Fin 2))) r • x, by rw [map_smul, map_smulₛₗ]; rfl⟩
  rw [hc0] at hm'
  show d m = m
  rw [← hm', hidem]

/-- A map right at one vertex is right at all. -/
theorem IsRightAt.all {φ : S ⟶ T} {F : H.obj S →ₛₗ[(U.map φ).hom] H.obj T} {s₀ : S}
    (hF : H.IsRightAt φ F s₀) (s : S) : H.IsRightAt φ F s := by
  intro m
  rcases eq_or_ne s s₀ with rfl | hs
  · exact hF m
  let e : of (Fin 2) ⟶ S := homMk ![s₀, s]
  have he : Function.Injective e := fun a b h => by
    revert h
    fin_cases a <;> fin_cases b <;> intro h <;>
      first | rfl | exact absurd h hs | exact absurd h hs.symm
  have hG : ∀ G, H.IsRightAt (e ≫ φ) G (0 : Fin 2) → H.compMap rfl (H.map e he) F = G :=
    fun G hG => IsRightAt.eq H (fun m => (congrArg F (H.map_atVertex e he (0 : Fin 2) m)).trans
      (hF m)) hG
  have hval : ∀ G : H.obj (of (Fin 2)) →ₛₗ[(U.map (e ≫ φ)).hom] H.obj T,
      H.IsRightAt (e ≫ φ) G (0 : Fin 2) →
      G (H.atVertex (S := of (Fin 2)) (1 : Fin 2) m) = H.atVertex (φ s) m →
      F (H.atVertex s m) = H.atVertex (φ s) m := fun G h0 h1 => by
    refine Eq.trans ?_ h1
    refine Eq.trans ?_ (DFunLike.congr_fun (hG G h0) _)
    exact congrArg F (H.map_atVertex e he (1 : Fin 2) m).symm
  by_cases ht : φ s = φ s₀
  · obtain ⟨c, hc⟩ := H.exists_isRightAt (toPoint (of (Fin 2))) (0 : Fin 2)
    have hfac : toPoint (of (Fin 2)) ≫ vertex (φ s₀) = e ≫ φ :=
      FintypeCat.hom_ext _ _ fun i => by
        fin_cases i
        · rfl
        · exact ht.symm
    refine hval (H.compMap hfac c (H.atVertex (φ s₀))) (fun m => ?_) ?_
    · exact congrArg (H.atVertex (φ s₀)) ((hc m).trans (H.atVertex_point _ m))
    · exact (congrArg (H.atVertex (φ s₀)) (H.apply_atVertex_one hc m)).trans (by rw [ht])
  · have hφ : Function.Injective (e ≫ φ) := fun a b h => by
      revert h
      fin_cases a <;> fin_cases b <;> intro h <;>
        first | rfl | exact absurd h ht | exact absurd h.symm ht
    exact hval (H.map (e ≫ φ) hφ) (H.map_atVertex _ hφ _) (H.map_atVertex _ hφ _ m)

/-- The transition map along any map of nonempty sets. -/
noncomputable def mapAll (φ : S ⟶ T) : H.obj S →ₛₗ[(U.map φ).hom] H.obj T :=
  (H.exists_isRightAt φ (Classical.arbitrary S)).choose

/-- The transition map takes vertices to vertices. -/
theorem mapAll_atVertex (φ : S ⟶ T) (s : S) (m : H.obj point) :
    H.mapAll φ (H.atVertex s m) = H.atVertex (φ s) m :=
  (H.exists_isRightAt φ (Classical.arbitrary S)).choose_spec.all H s m

/-- Along injections it is the given map. -/
theorem mapAll_of_injective (φ : S ⟶ T) (hφ : Function.Injective φ) :
    H.mapAll φ = H.map φ hφ :=
  IsRightAt.eq H (s := Classical.arbitrary S) (H.mapAll_atVertex φ _) (H.map_atVertex φ hφ _)

/-- The transition map along the identity. -/
theorem mapAll_id (x : H.obj S) : H.mapAll (𝟙 S) x = x :=
  (H.isBaseChange (Classical.arbitrary S)).induction (p := fun x => H.mapAll (𝟙 S) x = x) x
    (map_zero _)
    (fun x y hx hy => by rw [map_add, hx, hy]) fun r m => by
      rw [map_smulₛₗ, H.mapAll_atVertex, U.map_id]
      rfl

/-- The transition maps compose. -/
theorem mapAll_comp (φ : S ⟶ T) (ψ : T ⟶ R) (x : H.obj S) :
    H.mapAll (φ ≫ ψ) x = H.mapAll ψ (H.mapAll φ x) :=
  DFunLike.congr_fun (show H.mapAll (φ ≫ ψ) = H.compMap rfl (H.mapAll φ) (H.mapAll ψ) from
    IsRightAt.eq H (s := Classical.arbitrary S) (H.mapAll_atVertex (φ ≫ ψ) _) fun m =>
      (congrArg (H.mapAll ψ) (H.mapAll_atVertex φ _ m)).trans (H.mapAll_atVertex ψ _ m)) x

omit [Nonempty S] [Nonempty T] [Nonempty R] in
/-- The value at any finite set: zero at the empty one. -/
abbrev Value (S : FintypeCat.{0}) : Type u :=
  (h : PLift (Nonempty S)) → @InjectiveSystem.obj U H S h.down

variable {S T R : FintypeCat.{0}}

open Classical in
/-- The transition maps on values. -/
noncomputable def valueMap (φ : S ⟶ T) : H.Value S →+ H.Value T where
  toFun x hT :=
    if hS : Nonempty S then (haveI := hS; haveI := hT.down; H.mapAll φ (x ⟨hS⟩)) else 0
  map_zero' := funext fun hT => by
    dsimp only [Pi.zero_apply]
    split_ifs <;> simp
  map_add' x y := funext fun hT => by
    dsimp only [Pi.add_apply]
    split_ifs <;> simp

/-- A transition map between nonempty sets. -/
theorem valueMap_apply [hS : Nonempty S] [hT : Nonempty T] (φ : S ⟶ T) (x : H.Value S) :
    H.valueMap φ x ⟨hT⟩ = H.mapAll φ (x ⟨hS⟩) :=
  dif_pos hS

/-- The values as a functor to abelian groups. -/
noncomputable def valueFunctor : FintypeCat.{0} ⥤ AddCommGrpCat.{u} where
  obj S := AddCommGrpCat.of (H.Value S)
  map φ := AddCommGrpCat.ofHom (H.valueMap φ)
  map_id S := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => funext fun ⟨hS⟩ => by
    exact (H.valueMap_apply (𝟙 S) x).trans (H.mapAll_id _))
  map_comp {S T R} φ ψ := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => funext fun ⟨hR⟩ => by
    show H.valueMap (φ ≫ ψ) x ⟨hR⟩ = H.valueMap ψ (H.valueMap φ x) ⟨hR⟩
    by_cases hS : Nonempty S
    · have : Nonempty T := hS.map φ
      rw [valueMap_apply, valueMap_apply, valueMap_apply, mapAll_comp]
    · refine (dif_neg hS).trans ?_
      by_cases hT : Nonempty T
      · rw [valueMap_apply, show H.valueMap φ x ⟨hT⟩ = 0 from dif_neg hS, map_zero]
      · exact (dif_neg hT : H.valueMap ψ (H.valueMap φ x) ⟨hR⟩ = 0).symm)

/-- The module over the nerve. -/
noncomputable def nerveModule : NerveModule U :=
  @PresheafOfModules.ofPresheaf FintypeCat.{0}ᵒᵖ _ (ringPresheaf U ⋙ forget₂ CommRingCat RingCat)
    (unopUnop _ ⋙ H.valueFunctor)
    (fun X => inferInstanceAs (Module (U.obj X.unop.unop) (H.Value X.unop.unop)))
    (fun X Y f r z => funext fun hY => by
      let φ := f.unop.unop
      show H.valueMap φ (fun h => r • z h) hY = U.map φ r • H.valueMap φ z hY
      obtain ⟨hY⟩ := hY
      by_cases hS : Nonempty X.unop.unop
      · have : Nonempty Y.unop.unop := hY
        refine (H.valueMap_apply φ _).trans ((map_smulₛₗ (H.mapAll φ) r (z ⟨hS⟩)).trans ?_)
        exact congrArg (_ • ·) (H.valueMap_apply φ z).symm
      · rw [show H.valueMap φ (fun h => r • z h) ⟨hY⟩ = 0 from dif_neg hS,
          show H.valueMap φ z ⟨hY⟩ = 0 from dif_neg hS, smul_zero])

/-- The value of the module at a nonempty set. -/
def valueEquiv (S : FintypeCat.{0}) [hS : Nonempty S] :
    (NerveModule.eval U S).obj H.nerveModule ≃ₗ[U.obj S] H.obj S where
  toFun x := x ⟨hS⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := fun ⟨_⟩ => y
  left_inv _ := funext fun ⟨_⟩ => rfl
  right_inv _ := rfl

/-- The transition maps of the module along injections are the given ones. -/
theorem valueEquiv_transition [Nonempty S] [Nonempty T] (φ : S ⟶ T) (hφ : Function.Injective φ)
    (x : (NerveModule.eval U S).obj H.nerveModule) :
    H.valueEquiv T (NerveModule.transition H.nerveModule φ x) = H.map φ hφ (H.valueEquiv S x) :=
  (H.valueMap_apply φ x).trans (DFunLike.congr_fun (H.mapAll_of_injective φ hφ) _)

/-- The module is cartesian. -/
theorem isCartesian_nerveModule : NerveModule.IsCartesian H.nerveModule := by
  intro S s
  rw [ConcreteCategory.isIso_iff_bijective]
  have : Nonempty S := ⟨s⟩
  let g : (NerveModule.eval U point).obj H.nerveModule →ₛₗ[(U.map (vertex s)).hom]
      (NerveModule.eval U S).obj H.nerveModule :=
    { toFun := NerveModule.transition H.nerveModule (vertex s)
      map_add' := map_add _
      map_smul' := ModuleCat.toSemilinearAddHom_smul
        ((NerveModule.restriction U (vertex s)).app _) }
  have hg : g.IsSemilinearBaseChange :=
    (H.isBaseChange s).of_equiv g (RingHom.id _) (RingHom.id _)
      (H.valueEquiv point).symm.toAddMonoidHom (H.valueEquiv S).symm.toAddMonoidHom
      Function.surjective_id (H.valueEquiv point).symm.surjective
      (H.valueEquiv S).symm.bijective (fun _ => rfl)
      (fun r m => map_smul (H.valueEquiv point).symm r m)
      (fun r y => map_smul (H.valueEquiv S).symm r y) fun m => by
        refine (H.valueEquiv S).symm_apply_eq.2 ?_
        exact ((H.valueEquiv_transition (vertex s) _ _).trans
          (congrArg _ ((H.valueEquiv point).apply_symm_apply m))).symm
  let := (U.map (vertex s)).hom.toAlgebra
  have hb := (LinearMap.isSemilinearBaseChange_iff g).1 hg
  have heq : ∀ z, (NerveModule.baseChange U (vertex s)).app H.nerveModule z = g.tensorLift z :=
    fun z => by
      refine (NerveModule.baseChange_app_apply _ _ z).trans (DFunLike.congr_fun
        (ModuleCat.extendScalars_addHom_ext fun a m => ?_ :
          ModuleCat.liftAddHom ((NerveModule.restriction U (vertex s)).app H.nerveModule) =
            g.tensorLift) z)
      exact ModuleCat.liftAddHom_tmul _ a m
  exact ⟨fun a b h => hb.1 ((heq a).symm.trans (h.trans (heq b))),
    fun y => (hb.2 y).imp fun z hz => (heq z).trans hz⟩

end InjectiveSystem

end DerivedGeometry.SupportConditions
