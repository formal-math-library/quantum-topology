/-
Base change of families of torsors on two charts.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Family
import Canon.Lemmas.AffineGroup.Torsor.Hom

/-!
# Base change of families of torsors

A family of torsors on a two-chart curve has a base change along every map of the parameter
rings.  A map of families is a base change: maps out of its source over a composite map of
parameters factor uniquely through its target, and a map over the identity has an inverse.

* `ClassicalLanglands.BunG.TwoChartTorsor.exists_hom`: base changes exist.
* `ClassicalLanglands.BunG.TwoChartTorsor.Hom.existsUnique_factor`: the universal property.
* `ClassicalLanglands.BunG.TwoChartTorsor.Hom.exists_inverse`: maps over the identity are
  isomorphisms.
-/

noncomputable section

open TensorProduct
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace ClassicalLanglands.BunG

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

namespace TwoChartTorsor

variable {C : TwoChartCurve k} {R R' R'' : Type u} [CommRing R] [Algebra k R] [CommRing R']
  [Algebra k R'] [CommRing R''] [Algebra k R'']

/-- Restriction to the overlap commutes with a change of the parameters. -/
theorem map_res {A₀ A : Type u} [CommRing A₀] [Algebra k A₀] [CommRing A] [Algebra k A]
    (i : A₀ →ₐ[k] A) (f : R →ₐ[k] R') (x : R ⊗[k] A₀) :
    Algebra.TensorProduct.map f (AlgHom.id k A)
        (Algebra.TensorProduct.map (AlgHom.id R R) i x) =
      Algebra.TensorProduct.map (AlgHom.id R' R') i
        (Algebra.TensorProduct.map f (AlgHom.id k A₀) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r a => simp
  | add x y hx hy => simp only [map_add, hx, hy]

variable (T : TwoChartTorsor H C R) (f : R →ₐ[k] R')

/-- A family has a base change along every map of the parameters. -/
theorem exists_hom : ∃ T' : TwoChartTorsor H C R', Nonempty (Hom f T T') := by
  let g₀ := T.P₀.baseChangeHom (Algebra.TensorProduct.map f (AlgHom.id k C.A₀))
  let g₁ := T.P₁.baseChangeHom (Algebra.TensorProduct.map f (AlgHom.id k C.A₁))
  let g := T.P.baseChangeHom (Algebra.TensorProduct.map f (AlgHom.id k C.A))
  obtain ⟨j₀, hj₀, -⟩ := g₀.existsUnique_extend (χ := (C.res₀ R').restrictScalars k)
    (fun b ↦ map_res C.i₀ f b) (g.comp T.ι₀ (χ := (Algebra.TensorProduct.map f
      (AlgHom.id k C.A)).comp ((C.res₀ R).restrictScalars k)) fun _ ↦ rfl)
  obtain ⟨j₁, hj₁, -⟩ := g₁.existsUnique_extend (χ := (C.res₁ R').restrictScalars k)
    (fun b ↦ map_res C.i₁ f b) (g.comp T.ι₁ (χ := (Algebra.TensorProduct.map f
      (AlgHom.id k C.A)).comp ((C.res₁ R).restrictScalars k)) fun _ ↦ rfl)
  exact ⟨⟨_, _, _, j₀, j₁⟩, ⟨⟨g₀.toAlgHom, g₁.toAlgHom, g.toAlgHom, g₀.map_algebraMap,
    g₁.map_algebraMap, g.map_algebraMap, g₀.isEquivariant, g₁.isEquivariant, g.isEquivariant,
    hj₀.symm, hj₁.symm⟩⟩⟩

variable {T f} {T' : TwoChartTorsor H C R'} {T'' : TwoChartTorsor H C R''}

namespace Hom

/-- A map of families is a base change: maps out of its source over a composite factor uniquely
through its target. -/
theorem existsUnique_factor (h : Hom f T T') {χ : R' →ₐ[k] R''} {χ' : R →ₐ[k] R''}
    (hχ : ∀ r, χ' r = χ (f r)) (g : Hom χ' T T'') :
    ∃! e : Hom χ T' T'', e.map₀.comp h.map₀ = g.map₀ ∧ e.map₁.comp h.map₁ = g.map₁ ∧
      e.map.comp h.map = g.map := by
  have hχ' : ∀ (A : Type u) [CommRing A] [Algebra k A] (b : R ⊗[k] A),
      Algebra.TensorProduct.map χ' (AlgHom.id k A) b = Algebra.TensorProduct.map χ (AlgHom.id k A)
        (Algebra.TensorProduct.map f (AlgHom.id k A) b) := fun A _ _ b ↦ by
    induction b using TensorProduct.induction_on with
    | zero => simp
    | tmul r a => simp [hχ]
    | add x y hx hy => simp only [map_add, hx, hy]
  obtain ⟨e₀, he₀, u₀⟩ := h.hom₀.existsUnique_extend (hχ' C.A₀) g.hom₀
  obtain ⟨e₁, he₁, u₁⟩ := h.hom₁.existsUnique_extend (hχ' C.A₁) g.hom₁
  obtain ⟨e, he, u⟩ := h.homOverlap.existsUnique_extend (hχ' C.A) g.homOverlap
  have hcomm : ∀ {A₀ : Type u} [CommRing A₀] [Algebra k A₀] {i : A₀ →ₐ[k] C.A}
      {P : AffineTorsor k H (R ⊗[k] A₀)} {P' : AffineTorsor k H (R' ⊗[k] A₀)}
      {P'' : AffineTorsor k H (R'' ⊗[k] A₀)}
      (ι : AffineTorsor.Hom ((Algebra.TensorProduct.map (AlgHom.id R R) i).restrictScalars k)
        P T.P)
      (ι' : AffineTorsor.Hom ((Algebra.TensorProduct.map (AlgHom.id R' R') i).restrictScalars k)
        P' T'.P)
      (ι'' : AffineTorsor.Hom
        ((Algebra.TensorProduct.map (AlgHom.id R'' R'') i).restrictScalars k) P'' T''.P)
      (a : AffineTorsor.Hom (Algebra.TensorProduct.map f (AlgHom.id k A₀)) P P')
      (d : AffineTorsor.Hom (Algebra.TensorProduct.map χ (AlgHom.id k A₀)) P' P'')
      (b : P.A →ₐ[k] P''.A), d.toAlgHom.comp a.toAlgHom = b →
      h.map.comp ι.toAlgHom = ι'.toAlgHom.comp a.toAlgHom →
      g.map.comp ι.toAlgHom = ι''.toAlgHom.comp b →
      e.toAlgHom.comp ι'.toAlgHom = ι''.toAlgHom.comp d.toAlgHom := by
    intro A₀ _ _ i P P' P'' ι ι' ι'' a d b hd hι hι''
    have hbase : (Algebra.TensorProduct.map χ (AlgHom.id k C.A)).comp
        ((Algebra.TensorProduct.map (AlgHom.id R' R') i).restrictScalars k) =
        ((Algebra.TensorProduct.map (AlgHom.id R'' R'') i).restrictScalars k).comp
          (Algebra.TensorProduct.map χ (AlgHom.id k A₀)) :=
      AlgHom.ext fun x ↦ map_res i χ x
    refine congrArg AffineTorsor.Hom.toAlgHom (a.extend_unique
      (e := e.comp ι' (χ := ((Algebra.TensorProduct.map (AlgHom.id R'' R'') i).restrictScalars
        k).comp (Algebra.TensorProduct.map χ (AlgHom.id k A₀))) fun x ↦
          (DFunLike.congr_fun hbase x).symm)
      (e' := ι''.comp d fun _ ↦ rfl) ?_)
    show (e.toAlgHom.comp ι'.toAlgHom).comp a.toAlgHom =
      (ι''.toAlgHom.comp d.toAlgHom).comp a.toAlgHom
    rw [AlgHom.comp_assoc, ← hι, ← AlgHom.comp_assoc, show e.toAlgHom.comp h.map = g.map from he,
      AlgHom.comp_assoc, hd]
    exact hι''
  refine ⟨⟨e₀.toAlgHom, e₁.toAlgHom, e.toAlgHom, e₀.map_algebraMap, e₁.map_algebraMap,
    e.map_algebraMap, e₀.isEquivariant, e₁.isEquivariant, e.isEquivariant,
    hcomm T.ι₀ T'.ι₀ T''.ι₀ h.hom₀ e₀ g.map₀ he₀ h.comm₀ g.comm₀,
    hcomm T.ι₁ T'.ι₁ T''.ι₁ h.hom₁ e₁ g.map₁ he₁ h.comm₁ g.comm₁⟩, ⟨he₀, he₁, he⟩, ?_⟩
  exact fun e' ⟨h₀, h₁, h₂⟩ ↦ Hom.ext (congrArg AffineTorsor.Hom.toAlgHom (u₀ e'.hom₀ h₀))
    (congrArg AffineTorsor.Hom.toAlgHom (u₁ e'.hom₁ h₁))
    (congrArg AffineTorsor.Hom.toAlgHom (u e'.homOverlap h₂))

/-- A map over the identity of the parameters has an inverse. -/
theorem exists_inverse {T₁ : TwoChartTorsor H C R} (h : Hom (AlgHom.id k R) T T₁) :
    ∃ h' : Hom (AlgHom.id k R) T₁ T,
      (h'.map₀.comp h.map₀ = AlgHom.id k T.P₀ ∧ h'.map₁.comp h.map₁ = AlgHom.id k T.P₁ ∧
        h'.map.comp h.map = AlgHom.id k T.P) ∧
      (h.map₀.comp h'.map₀ = AlgHom.id k T₁.P₀ ∧ h.map₁.comp h'.map₁ = AlgHom.id k T₁.P₁ ∧
        h.map.comp h'.map = AlgHom.id k T₁.P) := by
  obtain ⟨h', ⟨e₀, e₁, e⟩, -⟩ := h.existsUnique_factor (χ := AlgHom.id k R) (fun _ ↦ rfl) (Hom.id T)
  refine ⟨h', ⟨e₀, e₁, e⟩, ?_⟩
  have key : ∀ {X Y : Type u} [CommRing X] [Algebra k X] [CommRing Y] [Algebra k Y]
      (a : X →ₐ[k] Y) (b : Y →ₐ[k] X), Function.Bijective a → b.comp a = AlgHom.id k X →
      a.comp b = AlgHom.id k Y := fun a b ha hba ↦ AlgHom.ext fun y ↦ by
    obtain ⟨x, rfl⟩ := ha.2 y
    rw [AlgHom.comp_apply, ← AlgHom.comp_apply b a, hba]
    rfl
  have hid : ∀ (A : Type u) [CommRing A] [Algebra k A] (b : R ⊗[k] A),
      Algebra.TensorProduct.map (AlgHom.id k R) (AlgHom.id k A) b = b := fun A _ _ b ↦ by simp
  exact ⟨key _ _ (h.hom₀.bijective (hid _)) e₀,
    key _ _ (h.hom₁.bijective (hid _)) e₁,
    key _ _ (h.homOverlap.bijective (hid _)) e⟩

end Hom

end TwoChartTorsor

end ClassicalLanglands.BunG
