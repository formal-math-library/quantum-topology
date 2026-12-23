/-
Morphisms between subquotients of equivariant free sheaves.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.Subquotient
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.BoundedCoherent
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Coherent
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Syzygies

/-!
# Morphisms between subquotients

Linear maps of the ambient free modules that keep sections and weights and commute with restriction
up to sections set to zero give a morphism of the sheaves of subquotients, which may raise weights
by a number.  A sequence of modules is short exact when it is so on every open in every weight.
These give the short exact sequences of the two components of the locus of a crossing.

## Main definitions

* `GradedRingDiagram.Subquotient.LinearHom`: linear maps that descend, raising weights by `m`.
* `Subquotient.LinearHom.toHom`, `Subquotient.LinearHom.toHomTwist`: their morphisms.

## Main results

* `AlgebraicGeometry.GradedRingDiagram.shortExact_of_forall`
-/

open CategoryTheory Limits

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P : Type} [Preorder P] {X : GradedRingDiagram P}

/-- A sequence of modules is exact with a monomorphism first when it is so on every open in every
weight. -/
theorem exact_and_mono_of_forall (S : ShortComplex X.Modules)
    (hf : ∀ A, Function.Injective (S.f.hom.app A))
    (hex : ∀ A (x : S.X₂.obj.obj A), S.g.hom.app A x = 0 → ∃ y, S.f.hom.app A y = x) :
    S.Exact ∧ Mono S.f := by
  refine ⟨?_, ⟨fun {T} u v h => ?_⟩⟩
  · rw [ShortComplex.exact_iff_isZero_homology, IsZero.iff_id_eq_zero]
    ext A y
    have : IsZero ((evalAt A).obj S.homology) :=
      (((ShortComplex.exact_iff_isZero_homology _).1 ((ShortComplex.moduleCat_exact_iff _).2
        (fun x hx => hex A x hx : ∀ x, (S.map (evalAt A)).g x = 0 → _))).of_iso
          (S.mapHomologyIso (evalAt A)).symm)
    have := ModuleCat.subsingleton_of_isZero this
    exact Subsingleton.elim (α := ((evalAt A).obj S.homology : ModuleCat ℂ)) _ _
  · ext A y
    exact hf A (ConcreteCategory.congr_hom
      (congrArg (fun φ : T ⟶ S.X₂ => φ.hom.app A) h) y)

/-- A sequence of modules is short exact when it is so on every open in every weight. -/
theorem shortExact_of_forall (S : ShortComplex X.Modules)
    (hf : ∀ A, Function.Injective (S.f.hom.app A))
    (hex : ∀ A (x : S.X₂.obj.obj A), S.g.hom.app A x = 0 → ∃ y, S.f.hom.app A y = x)
    (hg : ∀ A, Function.Surjective (S.g.hom.app A)) : S.ShortExact := by
  obtain ⟨h₁, h₂⟩ := exact_and_mono_of_forall S hf hex
  refine ShortComplex.ShortExact.mk' h₁ h₂ ⟨fun {T} u v h => ?_⟩
  ext A z
  obtain ⟨x, rfl⟩ := hg A z
  exact ConcreteCategory.congr_hom (congrArg (fun φ : S.X₂ ⟶ T => φ.hom.app A) h) x

namespace Subquotient

variable {ι κ : Type}

/-- Linear maps on every open from the sections of `S` to those of `T` that raise weights by `m`,
keep the sections set to zero and commute with restriction up to these. -/
structure LinearHom (S : X.Subquotient ι) (T : X.Subquotient κ) (m : ℤ) where
  /-- The linear maps. -/
  lin : ∀ U, (ι → X.ring U) →ₗ[X.ring U] (κ → X.ring U)
  mem_num : ∀ U v, v ∈ S.num U → lin U v ∈ T.num U
  mem_den : ∀ U v, v ∈ S.num U → v ∈ S.den U → lin U v ∈ T.den U
  piece : ∀ U v (k : ℤ), v ∈ S.num U → (∀ i, v i ∈ X.piece U (k - S.exp i)) →
    ∀ j, lin U v j ∈ X.piece U (k + m - T.exp j)
  natural : ∀ {U V : P} (h : U ≤ V) v, v ∈ S.num U →
    X.res h ∘ lin U v - lin V (X.res h ∘ v) ∈ T.den V

/-- A morphism inside one open multiplies. -/
theorem act_homMk {U : P} {k l : ℤ} {f : X.ring U} (hf : f ∈ X.piece U (l - k))
    (v : ι → X.ring U) :
    act (Site.homMk (A := (⟨U, l⟩ : X.Site)) le_rfl hf : (⟨U, k⟩ : X.Site) ⟶ ⟨U, l⟩) v = f • v :=
  (act_of_le (A := (⟨U, k⟩ : X.Site)) (B := (⟨U, l⟩ : X.Site)) _ le_rfl v).trans
    (congrArg (fun w : ι → X.ring U => f • w) (funext fun i => X.res_self U (v i)))

/-- A function carrying all sections into those set to zero kills the sheaf. -/
theorem map_eq_zero_of_smul_mem (S : X.Subquotient ι) {U : P} {k l : ℤ} {f : X.ring U}
    (hf : f ∈ X.piece U (l - k)) (h : ∀ v ∈ S.num U, f • v ∈ S.den U)
    (y : S.toModule.obj.obj (⟨U, k⟩ : X.Site)) :
    S.toModule.obj.map (Site.homMk (A := (⟨U, l⟩ : X.Site)) le_rfl hf) y = 0 := by
  obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  refine (Submodule.Quotient.mk_eq_zero (S.weightZero (⟨U, l⟩ : X.Site))).2 ?_
  show act (Site.homMk (A := (⟨U, l⟩ : X.Site)) le_rfl hf : (⟨U, k⟩ : X.Site) ⟶ ⟨U, l⟩) v ∈ S.den U
  rw [act_homMk]
  exact h v hv.1

/-- A function regular on the sections modulo those set to zero is injective on the sheaf. -/
theorem map_injective_of_smul_mem (S : X.Subquotient ι) {U : P} {k l : ℤ} {f : X.ring U}
    (hf : f ∈ X.piece U (l - k)) (h : ∀ v ∈ S.num U, f • v ∈ S.den U → v ∈ S.den U) :
    Function.Injective (S.toModule.obj.map (Site.homMk (A := (⟨U, l⟩ : X.Site)) le_rfl hf) :
      S.toModule.obj.obj (⟨U, k⟩ : X.Site) → S.toModule.obj.obj (⟨U, l⟩ : X.Site)) := by
  refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
  obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have h0 : act (Site.homMk (A := (⟨U, l⟩ : X.Site)) le_rfl hf : (⟨U, k⟩ : X.Site) ⟶ ⟨U, l⟩) v ∈
      S.den U :=
    (Submodule.Quotient.mk_eq_zero (S.weightZero (⟨U, l⟩ : X.Site))).1 hy
  rw [act_homMk] at h0
  exact (Submodule.Quotient.mk_eq_zero _).2 (h v hv.1 h0)

/-- A section of some weight is one on every closed subscheme. -/
theorem mem_weightPart_restrictTo (S : X.Subquotient ι) {I : ∀ U, Ideal (X.ring U)}
    (hI : ∀ {U V : P} (h : U ≤ V), ∀ x ∈ I U, X.res h x ∈ I V) {A : X.Site} {v : ι → X.ring A.pos}
    (h : v ∈ S.weightPart A) : v ∈ (S.restrictTo I hI).weightPart A :=
  ⟨h.1, h.2⟩

namespace LinearHom

variable {S : X.Subquotient ι} {T : X.Subquotient κ} {m : ℤ} (L : S.LinearHom T m)

/-- The map of sections from weight `k` to weight `l = k + m`. -/
def quotMap (U : P) (k l : ℤ) (h : l = k + m) :
    (S.weightPart (⟨U, k⟩ : X.Site) ⧸ S.weightZero (⟨U, k⟩ : X.Site)) →ₗ[ℂ]
      T.weightPart (⟨U, l⟩ : X.Site) ⧸ T.weightZero (⟨U, l⟩ : X.Site) :=
  Submodule.mapQ _ _ (((L.lin U).restrictScalars ℂ).restrict fun v hv =>
      ⟨L.mem_num U v hv.1, fun j => h ▸ L.piece U v k hv.1 hv.2 j⟩)
    fun v hv => L.mem_den U v.1 v.2.1 hv

/-- It commutes with the morphisms of opens and weights. -/
theorem act_sub_act_mem {U V : P} {k k' l l' : ℤ} (f : (⟨U, k⟩ : X.Site) ⟶ ⟨V, l⟩)
    (f' : (⟨U, k'⟩ : X.Site) ⟶ ⟨V, l'⟩) (hf : f'.1 = f.1) {v : ι → X.ring U} (hv : v ∈ S.num U) :
    act f' (L.lin U v) - L.lin V (act f v) ∈ T.den V := by
  by_cases h : U ≤ V
  · rw [act_of_le f' h, act_of_le f h, map_smul, hf, ← smul_sub]
    exact Submodule.smul_mem _ _ (L.natural h v hv)
  · rw [act_of_not_le f' h, act_of_not_le f h, map_zero, sub_zero]
    exact zero_mem _

/-- The morphism of linear maps that keep weights. -/
def toHom (L : S.LinearHom T 0) : S.toModule ⟶ T.toModule :=
  ObjectProperty.homMk
    { app := fun A => ModuleCat.ofHom (L.quotMap A.pos A.wt A.wt (add_zero _).symm)
      naturality := fun _ B f => ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext
        fun v => ((Submodule.Quotient.eq (T.weightZero B)).2
          (L.act_sub_act_mem (v := v.1) f f rfl v.2.1)).symm)) }

/-- The morphism of linear maps that raise weights by `m`, from the twist. -/
def toHomTwist : (X.twist m).obj S.toModule ⟶ T.toModule :=
  ObjectProperty.homMk
    { app := fun A => ModuleCat.ofHom (L.quotMap A.pos (A.wt - m) A.wt (sub_add_cancel _ _).symm)
      naturality := fun _ B f => ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext
        fun v => ((Submodule.Quotient.eq (T.weightZero B)).2
          (L.act_sub_act_mem (v := v.1) ((Site.shiftWeight m).map f) f
            (Site.shiftWeight_map_coe m f).symm v.2.1)).symm)) }

/-- The morphism on a section. -/
theorem toHom_app_mk (L : S.LinearHom T 0) {A : X.Site} (v : S.weightPart A) :
    L.toHom.hom.app A (Submodule.Quotient.mk v) = Submodule.Quotient.mk
      (⟨L.lin A.pos v.1, L.mem_num A.pos v.1 v.2.1,
        fun j => by simpa using L.piece A.pos v.1 A.wt v.2.1 v.2.2 j⟩ : T.weightPart A) :=
  rfl

/-- A section goes to zero when its image is one set to zero. -/
theorem toHom_eq_zero_iff (L : S.LinearHom T 0) {A : X.Site} (v : S.weightPart A) :
    L.toHom.hom.app A (Submodule.Quotient.mk v) = 0 ↔ L.lin A.pos v.1 ∈ T.den A.pos :=
  (L.toHom_app_mk v).symm ▸ Submodule.Quotient.mk_eq_zero (T.weightZero A)

/-- The same from the twist. -/
theorem toHomTwist_eq_zero_iff {A : X.Site} (v : S.weightPart ((Site.shiftWeight m).obj A)) :
    L.toHomTwist.hom.app A (Submodule.Quotient.mk v) = 0 ↔ L.lin A.pos v.1 ∈ T.den A.pos :=
  Submodule.Quotient.mk_eq_zero (T.weightZero A)

/-- A composite vanishes when the composite of the linear maps lands among the sections set to
zero. -/
theorem toHom_comp_eq_zero {μ : Type} {S' : X.Subquotient μ} (L' : S'.LinearHom S 0)
    (L : S.LinearHom T 0) (h : ∀ U, ∀ v ∈ S'.num U, L.lin U (L'.lin U v) ∈ T.den U) :
    L'.toHom ≫ L.toHom = 0 := by
  ext A y
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact (L.toHom_eq_zero_iff _).2 (h A.pos v.1 v.2.1)

end LinearHom

end Subquotient

end AlgebraicGeometry.GradedRingDiagram

end
