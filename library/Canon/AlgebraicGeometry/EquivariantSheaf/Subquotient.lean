/-
Equivariant sheaves cut out of free ones.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.Basic
import Mathlib.RingTheory.Ideal.Operations

/-!
# Subquotients of equivariant free sheaves

Integers `exp i` give the free sheaf with one coordinate for each `i` in which the `i`-th basis
vector has weight `exp i`.  Two submodules of it on every open, compatible with restriction, give
the sheaf whose sections of weight `k` are the sections of weight `k` of the first modulo those in
the second.  Such data have restrictions to closed subschemes, so they give structure sheaves of
stable closed subschemes and the line bundles on them.

The products of sections, and the pullbacks of sections, span data of the same kind.  These give the
tensor product and the pullback of the sheaves if the first submodules are direct summands, as those
of a bundle are; in general they depend on the data and not on the sheaf alone.

## Main definitions

* `GradedRingDiagram.Subquotient`: the data.
* `GradedRingDiagram.Subquotient.toModule`: the sheaf.
* `Subquotient.unit`, `Subquotient.restrictTo`: structure sheaves and restrictions.
* `Subquotient.tensorSpan`, `Subquotient.pullbackSpan`: spans of products and of pullbacks.
-/

open CategoryTheory

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P Q : Type} [Preorder P] [Preorder Q]

/-- Weights for the basis vectors of the free module on `ι` and two submodules of it on every
open, kept by restriction. -/
def Subquotient (X : GradedRingDiagram P) (ι : Type) : Type :=
  (ι → ℤ) × {S : (∀ U, Submodule (X.ring U) (ι → X.ring U)) ×
      (∀ U, Submodule (X.ring U) (ι → X.ring U)) //
    ∀ {U V : P} (h : U ≤ V) (v : ι → X.ring U),
      (v ∈ S.1 U → X.res h ∘ v ∈ S.1 V) ∧ (v ∈ S.2 U → X.res h ∘ v ∈ S.2 V)}

namespace Subquotient

variable {X : GradedRingDiagram P} {Y : GradedRingDiagram Q} {ι κ : Type}

/-- The weights of the basis vectors. -/
abbrev exp (S : X.Subquotient ι) : ι → ℤ := S.1

/-- The submodule of sections. -/
abbrev num (S : X.Subquotient ι) : ∀ U, Submodule (X.ring U) (ι → X.ring U) := S.2.1.1

/-- The sections that are set to zero. -/
abbrev den (S : X.Subquotient ι) : ∀ U, Submodule (X.ring U) (ι → X.ring U) := S.2.1.2

/-- Restriction keeps the sections. -/
theorem res_num (S : X.Subquotient ι) {U V : P} (h : U ≤ V) (v : ι → X.ring U)
    (hv : v ∈ S.num U) : X.res h ∘ v ∈ S.num V :=
  (S.2.2 h v).1 hv

/-- Restriction keeps the sections that are set to zero. -/
theorem res_den (S : X.Subquotient ι) {U V : P} (h : U ≤ V) (v : ι → X.ring U)
    (hv : v ∈ S.den U) : X.res h ∘ v ∈ S.den V :=
  (S.2.2 h v).2 hv

/-- The sections of weight `A.wt` on the open `A.pos`. -/
def weightPart (S : X.Subquotient ι) (A : X.Site) : Submodule ℂ (ι → X.ring A.pos) where
  carrier := {v | v ∈ S.num A.pos ∧ ∀ i, v i ∈ X.piece A.pos (A.wt - S.exp i)}
  add_mem' h h' := ⟨add_mem h.1 h'.1, fun i => add_mem (h.2 i) (h'.2 i)⟩
  zero_mem' := ⟨zero_mem _, fun _ => zero_mem _⟩
  smul_mem' c _ h := ⟨by
    rw [← algebraMap_smul (X.ring A.pos) c]
    exact Submodule.smul_mem _ _ h.1, fun i => Submodule.smul_mem _ c (h.2 i)⟩

/-- The sections of weight `A.wt` that are set to zero. -/
def weightZero (S : X.Subquotient ι) (A : X.Site) : Submodule ℂ (S.weightPart A) :=
  ((S.den A.pos).restrictScalars ℂ).comap (S.weightPart A).subtype

/-- Restriction followed by multiplication by a morphism of opens and weights. -/
def act {A B : X.Site} (f : A ⟶ B) : (ι → X.ring A.pos) →ₗ[ℂ] (ι → X.ring B.pos) where
  toFun v i := Site.compVal A (v i) f.1
  map_add' v w := funext fun i => by
    simp only [Site.compVal, Pi.add_apply]
    split_ifs <;> simp [add_mul]
  map_smul' c v := funext fun i => by
    simp only [Site.compVal, Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

/-- Inside the first open a morphism restricts and multiplies. -/
theorem act_of_le {A B : X.Site} (f : A ⟶ B) (h : A.pos ≤ B.pos) (v : ι → X.ring A.pos) :
    act f v = f.1 • (X.res h ∘ v) :=
  funext fun i => (Site.compVal_eq (fun hn => absurd le_rfl hn) f.1 h).trans (mul_comm _ _)

/-- Elsewhere it is zero. -/
theorem act_of_not_le {A B : X.Site} (f : A ⟶ B) (h : ¬A.pos ≤ B.pos) (v : ι → X.ring A.pos) :
    act f v = 0 :=
  funext fun i => Site.compVal_of_not_le (A := A) (v i) f h

/-- A morphism keeps sections and their weights. -/
theorem act_mem (S : X.Subquotient ι) {A B : X.Site} (f : A ⟶ B) {v : ι → X.ring A.pos}
    (hv : v ∈ S.weightPart A) : act f v ∈ S.weightPart B := by
  by_cases h : A.pos ≤ B.pos
  · rw [act_of_le f h]
    refine ⟨Submodule.smul_mem _ _ (S.res_num h v hv.1), fun i => ?_⟩
    rw [show B.wt - S.exp i = (B.wt - A.wt) + (A.wt - S.exp i) by ring]
    exact mul_mem_piece f.2.1 (res_mem_piece h (hv.2 i))
  · rw [act_of_not_le f h]
    exact zero_mem _

/-- A morphism keeps the sections that are set to zero. -/
theorem act_mem_den (S : X.Subquotient ι) {A B : X.Site} (f : A ⟶ B) {v : ι → X.ring A.pos}
    (hv : v ∈ S.den A.pos) : act f v ∈ S.den B.pos := by
  by_cases h : A.pos ≤ B.pos
  · rw [act_of_le f h]
    exact Submodule.smul_mem _ _ (S.res_den h v hv)
  · rw [act_of_not_le f h]
    exact zero_mem _

/-- The map of sections of a morphism. -/
def sectionMap (S : X.Subquotient ι) {A B : X.Site} (f : A ⟶ B) :
    (S.weightPart A ⧸ S.weightZero A) →ₗ[ℂ] S.weightPart B ⧸ S.weightZero B :=
  Submodule.mapQ _ _ ((act f).restrict fun _ hv => S.act_mem f hv) fun v hv => by
    exact S.act_mem_den f (v := v.1) hv

/-- The identity acts as one. -/
theorem sectionMap_id (S : X.Subquotient ι) (A : X.Site) :
    S.sectionMap (𝟙 A) = LinearMap.id :=
  Submodule.linearMap_qext _ (LinearMap.ext fun v =>
    congrArg Submodule.Quotient.mk (Subtype.ext (funext fun i => by
      show Site.compVal A (v.1 i) (1 : X.ring A.pos) = v.1 i
      rw [Site.compVal_eq (fun hn => absurd le_rfl hn) _ le_rfl, X.res_self, mul_one])))

/-- Composites act one after the other. -/
theorem sectionMap_comp (S : X.Subquotient ι) {A B D : X.Site} (f : A ⟶ B) (g : B ⟶ D) :
    S.sectionMap (f ≫ g) = S.sectionMap g ∘ₗ S.sectionMap f :=
  Submodule.linearMap_qext _ (LinearMap.ext fun v =>
    congrArg Submodule.Quotient.mk (Subtype.ext (funext fun i => by
      show Site.compVal A (v.1 i) (Site.compVal A f.1 g.1) =
        Site.compVal B (Site.compVal A (v.1 i) f.1) g.1
      by_cases hBD : B.pos ≤ D.pos
      · rw [Site.compVal_eq f.2.2 _ hBD]
        by_cases hAB : A.pos ≤ B.pos
        · rw [Site.compVal_eq (fun hn => absurd le_rfl hn) _ (hAB.trans hBD),
            Site.compVal_eq (A := B) (fun hn => absurd le_rfl hn) _ hBD,
            Site.compVal_eq (fun hn => absurd le_rfl hn) f.1 hAB, map_mul, X.res_trans,
            mul_assoc]
        · rw [f.2.2 hAB, map_zero, zero_mul]
          simp [Site.compVal, hAB]
      · rw [Site.compVal_of_not_le _ g hBD, Site.compVal_of_not_le _ g hBD]
        simp [Site.compVal])))

/-- The maps of sections depend linearly on the morphism. -/
theorem sectionMap_linear (S : X.Subquotient ι) {A B : X.Site} (r : ℂ) (f g : A ⟶ B) :
    S.sectionMap (r • f + g) = r • S.sectionMap f + S.sectionMap g :=
  Submodule.linearMap_qext _ (LinearMap.ext fun v =>
    congrArg Submodule.Quotient.mk (Subtype.ext (funext fun i => by
      show Site.compVal A (v.1 i) (r • f.1 + g.1) =
        r • Site.compVal A (v.1 i) f.1 + Site.compVal A (v.1 i) g.1
      simp only [Site.compVal]
      split_ifs <;> simp [mul_add])))

/-- The sheaf of a subquotient. -/
def toModule (S : X.Subquotient ι) : X.Modules where
  obj :=
    { obj := fun A => ModuleCat.of ℂ (S.weightPart A ⧸ S.weightZero A)
      map := fun f => ModuleCat.ofHom (S.sectionMap f)
      map_id := fun A => ModuleCat.hom_ext (S.sectionMap_id A)
      map_comp := fun f g => ModuleCat.hom_ext (S.sectionMap_comp f g) }
  property := fun _ _ r f g => ModuleCat.hom_ext (S.sectionMap_linear r f g)

/-- The structure sheaf. -/
def unit (X : GradedRingDiagram P) : X.Subquotient PUnit :=
  (fun _ => 0, ⟨(fun _ => ⊤, fun _ => ⊥), fun _ v => ⟨fun _ => Submodule.mem_top, fun hv => by
    rw [Submodule.mem_bot] at hv ⊢
    subst hv
    exact funext fun _ => map_zero _⟩⟩)

/-- The products of a section of `A` and one of `B`. -/
def productSubmodule {R : Type} [CommRing R] (A : Submodule R (ι → R)) (B : Submodule R (κ → R)) :
    Submodule R (ι × κ → R) :=
  Submodule.span R {u | ∃ v ∈ A, ∃ w ∈ B, u = fun p => v p.1 * w p.2}

/-- A map of rings carries products to products. -/
theorem comp_mem_productSubmodule {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R')
    {A : Submodule R (ι → R)} {B : Submodule R (κ → R)} {A' : Submodule R' (ι → R')}
    {B' : Submodule R' (κ → R')} (hA : ∀ v ∈ A, f ∘ v ∈ A') (hB : ∀ w ∈ B, f ∘ w ∈ B')
    {u : ι × κ → R} (hu : u ∈ productSubmodule A B) : f ∘ u ∈ productSubmodule A' B' := by
  induction hu using Submodule.span_induction with
  | mem u h =>
    obtain ⟨v, hv, w, hw, rfl⟩ := h
    exact Submodule.subset_span ⟨_, hA v hv, _, hB w hw, funext fun p => map_mul f _ _⟩
  | zero => exact (show f ∘ (0 : ι × κ → R) = 0 from funext fun _ => map_zero f) ▸ zero_mem _
  | add a b _ _ ha hb =>
    rw [show f ∘ (a + b) = f ∘ a + f ∘ b from funext fun _ => map_add f _ _]
    exact add_mem ha hb
  | smul r a _ ha =>
    rw [show f ∘ (r • a) = f r • (f ∘ a) from funext fun _ => map_mul f _ _]
    exact Submodule.smul_mem _ _ ha

/-- Restriction keeps sums of sections of two kinds. -/
theorem comp_mem_sup {U V : P} (h : U ≤ V) {M N : Submodule (X.ring U) (ι → X.ring U)}
    {M' N' : Submodule (X.ring V) (ι → X.ring V)} (hM : ∀ v ∈ M, X.res h ∘ v ∈ M')
    (hN : ∀ v ∈ N, X.res h ∘ v ∈ N') {u : ι → X.ring U} (hu : u ∈ M ⊔ N) :
    X.res h ∘ u ∈ M' ⊔ N' := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hu
  rw [show X.res h ∘ (a + b) = X.res h ∘ a + X.res h ∘ b from funext fun _ => map_add _ _ _]
  exact add_mem (Submodule.mem_sup_left (hM a ha)) (Submodule.mem_sup_right (hN b hb))

/-- The span of the products of sections, inside the product of the free sheaves.  For direct
summands this is the tensor product. -/
def tensorSpan (S : X.Subquotient ι) (T : X.Subquotient κ) : X.Subquotient (ι × κ) :=
  (fun p => S.exp p.1 + T.exp p.2, ⟨(fun U => productSubmodule (S.num U) (T.num U),
    fun U => productSubmodule (S.den U) (T.num U) ⊔ productSubmodule (S.num U) (T.den U)),
    fun h _ => ⟨fun hu =>
      comp_mem_productSubmodule (X.res h).toRingHom (S.res_num h) (T.res_num h) hu, fun hu =>
      comp_mem_sup h
        (fun _ ha => comp_mem_productSubmodule (X.res h).toRingHom (S.res_den h) (T.res_num h) ha)
        (fun _ hb => comp_mem_productSubmodule (X.res h).toRingHom (S.res_num h) (T.res_den h) hb)
        hu⟩⟩)

/-- Restriction keeps multiples of sections by a system of ideals. -/
theorem comp_mem_smul (S : X.Subquotient ι) {U V : P} (h : U ≤ V) {I : Ideal (X.ring U)}
    {J : Ideal (X.ring V)} (hIJ : ∀ x ∈ I, X.res h x ∈ J) {u : ι → X.ring U}
    (hu : u ∈ I • S.num U) : X.res h ∘ u ∈ J • S.num V := by
  refine Submodule.smul_induction_on hu (fun r hr v hv => ?_) fun x y hx hy => ?_
  · rw [show X.res h ∘ (r • v) = X.res h r • (X.res h ∘ v) from funext fun _ => map_mul _ _ _]
    exact Submodule.smul_mem_smul (hIJ r hr) (S.res_num h v hv)
  · rw [show X.res h ∘ (x + y) = X.res h ∘ x + X.res h ∘ y from funext fun _ => map_add _ _ _]
    exact add_mem hx hy

/-- The restriction to the closed subscheme of a system of ideals, as a sheaf on the whole. -/
def restrictTo (S : X.Subquotient ι) (I : ∀ U, Ideal (X.ring U))
    (hI : ∀ {U V : P} (h : U ≤ V), ∀ x ∈ I U, X.res h x ∈ I V) : X.Subquotient ι :=
  (S.exp, ⟨(S.num, fun U => S.den U ⊔ I U • S.num U), fun h u => ⟨S.res_num h u,
    fun hu => comp_mem_sup h (S.res_den h) (fun _ hb => S.comp_mem_smul h (hI h) hb) hu⟩⟩)

/-- Restriction keeps spans of pullbacks. -/
theorem comp_mem_span {U V : P} (φ : Map X Y) (h : U ≤ V)
    {M : Submodule (Y.ring (φ.base U)) (ι → Y.ring (φ.base U))}
    {M' : Submodule (Y.ring (φ.base V)) (ι → Y.ring (φ.base V))}
    (hM : ∀ v ∈ M, Y.res (φ.base_monotone h) ∘ v ∈ M') {u : ι → X.ring U}
    (hu : u ∈ Submodule.span (X.ring U) ((φ.app U ∘ ·) '' (M : Set _))) :
    X.res h ∘ u ∈ Submodule.span (X.ring V) ((φ.app V ∘ ·) '' (M' : Set _)) := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨v, hv, rfl⟩ := hu
    have e : (φ.app V ∘ (Y.res (φ.base_monotone h) ∘ v)) = X.res h ∘ (φ.app U ∘ v) :=
      funext fun i => (φ.natural h (v i)).symm
    exact Submodule.subset_span ⟨Y.res (φ.base_monotone h) ∘ v, hM v hv, e⟩
  | zero => exact (show X.res h ∘ (0 : ι → X.ring U) = 0 from funext fun _ => map_zero _) ▸
    zero_mem _
  | add a b _ _ ha hb =>
    rw [show X.res h ∘ (a + b) = X.res h ∘ a + X.res h ∘ b from funext fun _ => map_add _ _ _]
    exact add_mem ha hb
  | smul r a _ ha =>
    have e : X.res h ∘ (r • a) = X.res h r • (X.res h ∘ a) :=
      funext fun i => map_mul (X.res h) r (a i)
    rw [e]
    exact Submodule.smul_mem _ _ ha

/-- The span of the pullbacks of sections along a morphism, inside the free sheaf.  For direct
summands this is the pullback. -/
def pullbackSpan (φ : Map X Y) (S : Y.Subquotient ι) : X.Subquotient ι :=
  (S.exp, ⟨(fun U => Submodule.span (X.ring U) ((φ.app U ∘ ·) '' (S.num (φ.base U) : Set _)),
    fun U => Submodule.span (X.ring U) ((φ.app U ∘ ·) '' (S.den (φ.base U) : Set _))),
    fun {U V} h u => by
      have hn : ∀ v ∈ S.num (φ.base U), Y.res (φ.base_monotone h) ∘ v ∈ S.num (φ.base V) :=
        S.res_num (φ.base_monotone h)
      have hd : ∀ v ∈ S.den (φ.base U), Y.res (φ.base_monotone h) ∘ v ∈ S.den (φ.base V) :=
        S.res_den (φ.base_monotone h)
      exact ⟨fun hu => comp_mem_span (X := X) (Y := Y) (ι := ι) φ h hn (u := u) hu,
        fun hu => comp_mem_span (X := X) (Y := Y) (ι := ι) φ h hd (u := u) hu⟩⟩)

end Subquotient

end AlgebraicGeometry.GradedRingDiagram

end
