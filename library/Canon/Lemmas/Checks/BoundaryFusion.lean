/-
The fusion of boundary excitations by the comultiplication of the algebra of strips.
-/
import Canon.Lemmas.FusionFieldTheory.Dualizable.SimpleBasis
import Canon.TensorCat.GappedBoundary.Excitation
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Fusion by the comultiplication

Kitaev and Kong let the algebra of boundary strips act on two neighbouring excitations, `E'` and
then `E`, by its comultiplication: a strip with the string `x`, with `u : a' ⟶ x ⊙ a` before the
excitations and `v : x ⊙ c ⟶ c'` behind them, is cut between them along the simple labels of a
decomposition of `x ⊙ b`, where `b` is the label there. The states of the fused excitation are the
sums of pairs of states with a simple label between them.

## Main definitions

* `Checks.BoundaryFusion.stripAct`: the action of a strip on an excitation.
* `Checks.BoundaryFusion.total`: the sum of the joined states over the simple labels.

## Main results

* `Checks.BoundaryFusion.exists_fusion_iff`: an excitation is the fusion of two others, in the sense
  of the library, exactly when it has these states and this action.
-/

universe w v u v₂ u₂

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat TensorCat.BoundaryExcitation
open FusionFieldTheory.Dualizable
open scoped TensorProduct

namespace Checks.BoundaryFusion

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]

section Strip

variable (E : BoundaryExcitation k C M)

/-- The action of the strip with the string `x`, with `u` before the excitation and `v` behind
it. -/
def stripAct (x : C) {a b a' b' : M} (u : a' ⟶ x ⊙ₗ a) (v : x ⊙ₗ b ⟶ b') (e : E.obj a b) :
    E.obj a' b' :=
  E.mapLeft b' u (E.mapRight _ v (E.strip x a b e))

/-- A strip without string changes the two labels. -/
theorem stripAct_unit {a b a' b' : M} (f : a' ⟶ a) (g : b ⟶ b') (e : E.obj a b) :
    stripAct E (𝟙_ C) (f ≫ (λₗ a).inv) ((λₗ b).hom ≫ g) e = E.mapLeft b' f (E.mapRight a g e) := by
  rw [stripAct, E.strip_unit, E.mapRight_mapLeft, ← E.mapRight_comp, ← E.mapLeft_comp,
    Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]

/-- The strip whose ends are identities. -/
theorem stripAct_id (x : C) {a b : M} (e : E.obj a b) :
    stripAct E x (𝟙 _) (𝟙 _) e = E.strip x a b e := by
  rw [stripAct, E.mapRight_id, E.mapLeft_id]

end Strip

variable (S : SimpleBasis k M) {E E' E'' : BoundaryExcitation k C M}

/-- A decomposition of a label into simple ones. -/
structure Splitting (b : M) where
  /-- The number of summands. -/
  card : ℕ
  /-- The simple labels. -/
  label : Fin card → S.Index
  /-- The inclusions. -/
  incl (q : Fin card) : S.obj (label q) ⟶ b
  /-- The projections. -/
  proj (q : Fin card) : b ⟶ S.obj (label q)
  sum_eq : ∑ q, proj q ≫ incl q = 𝟙 b

/-- Every label has a decomposition. -/
theorem nonempty_splitting (b : M) : Nonempty (Splitting S b) := by
  obtain ⟨n, σ, i, p, -, -, h⟩ := S.exists_decomposition b
  exact ⟨⟨n, σ, i, p, h⟩⟩

/-- The decomposition of a label that is isomorphic to a simple one. -/
def Splitting.ofIso {b : M} (s : S.Index) (e : S.obj s ≅ b) : Splitting S b :=
  ⟨1, fun _ => s, fun _ => e.hom, fun _ => e.inv, by simp⟩

section Join

variable {S} {a c : M} {N : Type*} [AddCommGroup N] [Module k N]

/-- Joining two states along a label by joining them along its simple summands. -/
noncomputable def join (p : ∀ s, E.obj (S.obj s) c →ₗ[k] E'.obj a (S.obj s) →ₗ[k] N) {b : M}
    (D : Splitting S b) : E.obj b c →ₗ[k] E'.obj a b →ₗ[k] N :=
  ∑ q, (p (D.label q)).compl₁₂ (E.mapLeft c (D.incl q)) (E'.mapRight a (D.proj q))

/-- Joining two states along a decomposed label is the sum over its simple summands of the joined
states, the first state being restricted to the summand and the second projected to it. -/
theorem join_apply (p : ∀ s, E.obj (S.obj s) c →ₗ[k] E'.obj a (S.obj s) →ₗ[k] N) {b : M}
    (D : Splitting S b) (e : E.obj b c) (e' : E'.obj a b) : join p D e e' =
      ∑ q, p (D.label q) (E.mapLeft c (D.incl q) e) (E'.mapRight a (D.proj q) e') := by
  simp [join, LinearMap.sum_apply]

/-- Joining that is balanced in the middle label is joining along the simple summands. -/
theorem join_eq_of_balanced (ν : ∀ b, E.obj b c →ₗ[k] E'.obj a b →ₗ[k] N)
    (hν : ∀ ⦃b b' : M⦄ (f : b ⟶ b') (e : E.obj b' c) (e' : E'.obj a b),
      ν b' e (E'.mapRight a f e') = ν b (E.mapLeft c f e) e') {b : M} (D : Splitting S b) :
    join (fun s => ν (S.obj s)) D = ν b := by
  refine LinearMap.ext₂ fun e e' => ?_
  simp only [join_apply, hν, ← E.mapLeft_comp]
  rw [← LinearMap.sum_apply, ← map_sum, ← LinearMap.sum_apply, ← map_sum, D.sum_eq, E.mapLeft_id]

/-- The sum of the joined states over the simple labels. -/
noncomputable def total (p : ∀ s, E.obj (S.obj s) c →ₗ[k] E'.obj a (S.obj s) →ₗ[k] N) :
    (∀ s, E.obj (S.obj s) c ⊗[k] E'.obj a (S.obj s)) →ₗ[k] N :=
  ∑ s, TensorProduct.lift (p s) ∘ₗ LinearMap.proj s

variable (S E E' a c) in
/-- The pair of states with a simple label between them. -/
noncomputable def pair [DecidableEq S.Index] (s : S.Index) :
    E.obj (S.obj s) c →ₗ[k] E'.obj a (S.obj s) →ₗ[k]
      ∀ s, E.obj (S.obj s) c ⊗[k] E'.obj a (S.obj s) :=
  (TensorProduct.mk k _ _).compr₂
    (LinearMap.single k (fun s => E.obj (S.obj s) c ⊗[k] E'.obj a (S.obj s)) s)

/-- The total of a pair of states with the simple label `s` between them is the pair joined along
`s`. -/
theorem total_pair [DecidableEq S.Index]
    (p : ∀ s, E.obj (S.obj s) c →ₗ[k] E'.obj a (S.obj s) →ₗ[k] N) (s : S.Index)
    (e : E.obj (S.obj s) c) (e' : E'.obj a (S.obj s)) :
    total p (pair S E E' a c s e e') = p s e e' := by
  rw [total, LinearMap.sum_apply, Finset.sum_eq_single s]
  · simp [pair]
  · intro t _ ht
    simp [pair, Pi.single_eq_of_ne ht]
  · simp

/-- The total of two states that are joined along a decomposed label as pairs of states is what
joins them along this label. -/
theorem total_join [DecidableEq S.Index]
    (p : ∀ s, E.obj (S.obj s) c →ₗ[k] E'.obj a (S.obj s) →ₗ[k] N) {b : M} (D : Splitting S b)
    (e : E.obj b c) (e' : E'.obj a b) :
    total p (join (pair S E E' a c) D e e') = join p D e e' := by
  simp only [join_apply, map_sum, total_pair]

/-- Maps on the sums of pairs of states agree when they agree on pairs. -/
theorem ext_pair [DecidableEq S.Index]
    {f g : (∀ s, E.obj (S.obj s) c ⊗[k] E'.obj a (S.obj s)) →ₗ[k] N}
    (h : ∀ s e e', f (pair S E E' a c s e e') = g (pair S E E' a c s e e')) : f = g :=
  LinearMap.pi_ext' fun s => TensorProduct.ext' fun e e' => h s e e'

variable (p : ∀ s, E.obj (S.obj s) c →ₗ[k] E'.obj a (S.obj s) →ₗ[k] N)
  (hS : ∀ (s : S.Index) (f : S.obj s ⟶ S.obj s), ∃ r : k, f = r • 𝟙 _)
include hS

/-- A morphism of simple labels moves from one state to the other. -/
theorem balanced_simple {s t : S.Index} (g : S.obj s ⟶ S.obj t) (e : E.obj (S.obj t) c)
    (e' : E'.obj a (S.obj s)) : p t e (E'.mapRight a g e') = p s (E.mapLeft c g e) e' := by
  by_cases h : s = t
  · subst h
    obtain ⟨r, rfl⟩ := hS s g
    simp [E.mapLeft_id, E'.mapRight_id]
  · simp [S.eq_zero h g]

/-- So does a morphism of any labels, whatever their decompositions. -/
theorem join_balanced {b b' : M} (D : Splitting S b) (D' : Splitting S b') (f : b ⟶ b')
    (e : E.obj b' c) (e' : E'.obj a b) :
    join p D' e (E'.mapRight a f e') = join p D (E.mapLeft c f e) e' := by
  have h1 (q : Fin D'.card) : E'.mapRight a (D'.proj q) (E'.mapRight a f e') =
      ∑ r, E'.mapRight a (D.incl r ≫ f ≫ D'.proj q) (E'.mapRight a (D.proj r) e') := by
    simp only [← E'.mapRight_comp]
    rw [← LinearMap.sum_apply, ← map_sum]
    simp only [← Category.assoc (D.proj _) (D.incl _)]
    rw [← Preadditive.sum_comp, D.sum_eq, Category.id_comp]
  have h2 (r : Fin D.card) : E.mapLeft c (D.incl r) (E.mapLeft c f e) =
      ∑ q, E.mapLeft c (D.incl r ≫ f ≫ D'.proj q) (E.mapLeft c (D'.incl q) e) := by
    simp only [← E.mapLeft_comp]
    rw [← LinearMap.sum_apply, ← map_sum]
    simp only [Category.assoc]
    rw [← Preadditive.comp_sum, ← Preadditive.comp_sum, D'.sum_eq, Category.comp_id]
  simp only [join_apply, h1, h2, map_sum, LinearMap.sum_apply, balanced_simple p hS]
  exact Finset.sum_comm

/-- Joining along a simple label. -/
theorem join_simple (s : S.Index) (D : Splitting S (S.obj s)) : join p D = p s := by
  refine LinearMap.ext₂ fun e e' => ?_
  have h := join_balanced p hS (Splitting.ofIso S s (Iso.refl _)) D (𝟙 _) e e'
  rw [E'.mapRight_id, E.mapLeft_id] at h
  rw [h, join_apply]
  refine (Fin.sum_univ_one _).trans ?_
  change p s (E.mapLeft c (𝟙 _) e) (E'.mapRight a (𝟙 _) e') = p s e e'
  rw [E.mapLeft_id, E'.mapRight_id]

end Join

variable {S}

/-- **Fusion by the comultiplication.** Let `S` be the simple labels of the boundary, with only
scalars as endomorphisms. States `e` of `E` and `e'` of `E'` with a simple label between them are
joined by the maps of a fusion exactly when every state of `E''` is a unique sum of such joined
states and a strip acts on them by the comultiplication, the sum over the simple summands of its
string and the label between them. -/
theorem exists_fusion_iff (hS : ∀ (s : S.Index) (f : S.obj s ⟶ S.obj s), ∃ r : k, f = r • 𝟙 _)
    (p : ∀ a c s, E.obj (S.obj s) c →ₗ[k] E'.obj a (S.obj s) →ₗ[k] E''.obj a c) :
    (∃ P : Fusion E E' E'', ∀ a c s, P.pairing a (S.obj s) c = p a c s) ↔
      (∀ a c, Function.Bijective (total (p a c))) ∧
        ∀ (x : C) {a a' c c' : M} (u : a' ⟶ x ⊙ₗ a) (v : x ⊙ₗ c ⟶ c') (s : S.Index)
          (D : Splitting S (x ⊙ₗ S.obj s)) (e : E.obj (S.obj s) c) (e' : E'.obj a (S.obj s)),
          stripAct E'' x u v (p a c s e e') = ∑ q, p a' c' (D.label q)
            (stripAct E x (D.incl q) v e) (stripAct E' x u (D.proj q) e') := by
  classical
  have key {a' c' : M} (x : C) {a c : M} (u : a' ⟶ x ⊙ₗ a) (v : x ⊙ₗ c ⟶ c') (s : S.Index)
      (D : Splitting S (x ⊙ₗ S.obj s)) (e : E.obj (S.obj s) c) (e' : E'.obj a (S.obj s)) :
      ∑ q, p a' c' (D.label q) (stripAct E x (D.incl q) v e) (stripAct E' x u (D.proj q) e') =
        join (p a' c') D (E.mapRight _ v (E.strip x _ _ e))
          (E'.mapLeft _ u (E'.strip x _ _ e')) := by
    simp only [join_apply, stripAct, E'.mapRight_mapLeft]
  constructor
  · rintro ⟨P, hP⟩
    have hj (a c : M) {b : M} (D : Splitting S b) : join (p a c) D = P.pairing a b c := by
      rw [← join_eq_of_balanced (S := S) (fun b => P.pairing a b c)
        (fun b b' f e e' => P.balanced a c f e e') D]
      simp only [hP]
    refine ⟨fun a c => ?_, fun x a a' c c' u v s D e e' => ?_⟩
    · let D (b : M) := (nonempty_splitting S b).some
      obtain ⟨h, hh, -⟩ := P.universal a c (ModuleCat.of k
        (∀ s, E.obj (S.obj s) c ⊗[k] E'.obj a (S.obj s))) (fun b => join (pair S E E' a c) (D b))
        fun b b' f e e' => join_balanced _ hS (D b) (D b') f e e'
      refine Function.bijective_iff_has_inverse.2 ⟨h, fun z => ?_, fun z => ?_⟩
      · refine LinearMap.congr_fun (ext_pair (f := h ∘ₗ total (p a c)) (g := LinearMap.id)
          fun s e e' => ?_) z
        rw [LinearMap.comp_apply, total_pair, ← hP, hh, join_simple _ hS, LinearMap.id_apply]
      · have hu := (P.universal a c (E''.obj a c) (fun b => P.pairing a b c)
          fun b b' f e e' => P.balanced a c f e e').unique (y₁ := total (p a c) ∘ₗ h)
          (y₂ := LinearMap.id) (fun b e e' => ?_) fun b e e' => rfl
        · exact LinearMap.congr_fun hu z
        · rw [LinearMap.comp_apply, hh, total_join, hj]
    · rw [key, hj, P.pairing_mapLeft, P.pairing_mapRight, P.pairing_strip, stripAct, hP]
  · rintro ⟨hb, hc⟩
    let D (b : M) := (nonempty_splitting S b).some
    have hbal (a c : M) {b b' : M} (D : Splitting S b) (D' : Splitting S b') (f : b ⟶ b')
        (e : E.obj b' c) (e' : E'.obj a b) := join_balanced (p a c) hS D D' f e e'
    have hout {a a' c c' : M} (f : a' ⟶ a) (g : c ⟶ c') (s : S.Index) (e : E.obj (S.obj s) c)
        (e' : E'.obj a (S.obj s)) : p a' c' s (E.mapRight _ g e) (E'.mapLeft _ f e') =
          E''.mapLeft c' f (E''.mapRight a g (p a c s e e')) := by
      have h := hc (𝟙_ C) (f ≫ (λₗ a).inv) ((λₗ c).hom ≫ g) s
        (Splitting.ofIso S s (λₗ (S.obj s)).symm) e e'
      rw [stripAct_unit] at h
      refine (h.trans ((Fin.sum_univ_one _).trans ?_)).symm
      change p a' c' s (stripAct E (𝟙_ C) (λₗ (S.obj s)).inv ((λₗ c).hom ≫ g) e)
        (stripAct E' (𝟙_ C) (f ≫ (λₗ a).inv) (λₗ (S.obj s)).hom e') = _
      have h1 := stripAct_unit E (𝟙 (S.obj s)) g e
      have h2 := stripAct_unit E' f (𝟙 (S.obj s)) e'
      rw [Category.id_comp, E.mapLeft_id] at h1
      rw [Category.comp_id, E'.mapRight_id] at h2
      rw [h1, h2]
    refine ⟨{ pairing := fun a b c => join (p a c) (D b)
              pairing_mapLeft := fun {a a'} b c f e e' => ?_
              pairing_mapRight := fun a b {c c'} f e e' => ?_
              balanced := fun a b b' c f e e' => hbal a c (D b) (D b') f e e'
              pairing_strip := fun x a b c e e' => ?_
              universal := fun a c N ν hν => ?_ }, fun a c s => join_simple _ hS s _⟩
    · simp only [join_apply, E'.mapRight_mapLeft, map_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      have h := hout f (𝟙 c) _ (E.mapLeft c ((D b).incl q) e) (E'.mapRight a ((D b).proj q) e')
      rwa [E.mapRight_id, E''.mapRight_id] at h
    · simp only [join_apply, ← E.mapRight_mapLeft, map_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      have h := hout (𝟙 a) f _ (E.mapLeft c ((D b).incl q) e) (E'.mapRight a ((D b).proj q) e')
      rwa [E'.mapLeft_id, E''.mapLeft_id] at h
    · have h (q : Fin (D b).card) : E''.strip x a c (p a c _ (E.mapLeft c ((D b).incl q) e)
          (E'.mapRight a ((D b).proj q) e')) = join (p _ _) (D (x ⊙ₗ b))
            (E.strip x b c (E.mapLeft c ((D b).proj q ≫ (D b).incl q) e)) (E'.strip x a b e') := by
        rw [← stripAct_id, hc x _ _ _ (D _), key, E.mapRight_id, E'.mapLeft_id, E'.strip_mapRight,
          hbal _ _ (D (x ⊙ₗ b)), ← E.strip_mapLeft, ← E.mapLeft_comp]
      rw [join_apply (p a c), map_sum, Finset.sum_congr rfl fun q _ => h q, ← LinearMap.sum_apply,
        ← map_sum, ← map_sum, ← LinearMap.sum_apply, ← map_sum, (D b).sum_eq, E.mapLeft_id]
    · let t := LinearEquiv.ofBijective (total (p a c)) (hb a c)
      refine ⟨total (fun s => ν (S.obj s)) ∘ₗ t.symm.toLinearMap, fun b e e' => ?_, fun h hh => ?_⟩
      · have ht : t.symm (join (p a c) (D b) e e') = join (pair S E E' a c) (D b) e e' :=
          t.symm_apply_eq.2 (total_join (p a c) (D b) e e').symm
        rw [LinearMap.comp_apply, LinearEquiv.coe_coe, ht, total_join, join_eq_of_balanced ν hν]
      · refine (t.eq_comp_toLinearMap_symm _ _).2 (ext_pair fun s e e' => ?_)
        have ht : t (pair S E E' a c s e e') = join (p a c) (D (S.obj s)) e e' := by
          rw [join_simple _ hS]
          exact total_pair (p a c) s e e'
        rw [LinearMap.comp_apply, LinearEquiv.coe_coe, ht, hh, total_pair]

end Checks.BoundaryFusion
