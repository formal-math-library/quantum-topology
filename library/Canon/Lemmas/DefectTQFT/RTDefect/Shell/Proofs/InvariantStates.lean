/-
The states that the maps of all shells fix.
-/
import Canon.Lemmas.ComplementaryLemmas.PointDefects.Shells
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.IsoBraid
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.Proofs.SymmetryMap
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.Proofs.BallStates
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.Proofs.HalfTwistOperator
import Canon.Lemmas.FurtherNotions.RTDefect.LabelStrands

/-!
# The invariant states of a decorated sphere

What remains of the ball on a decorated sphere when its image under an embedding into itself is
removed is the shell of a map of the sphere to itself.  The map of this shell braids the strands and
turns them.  So the states that no symmetry changes are those that the maps of all shells fix.

## Main definitions and results

* `DefectTQFT.RTDefect.IsBordismMap Z M h H φ`: the map of a bordism of the sphere to itself.
* `DefectTQFT.RTDefect.exists_isBordismMap`: every shell has a map.
* `DefectTQFT.RTDefect.PointLabel.isInvariant_iff_isShell`: the invariant states.
-/

open CategoryTheory MonoidalCategory DGGPR TensorCat ComplementaryLemmas.RTDefect FurtherNotions.RTDefect
open Braid (BraidGroup)
open scoped Manifold ContDiff

noncomputable section

universe v u w

namespace DefectTQFT.RTDefect

section Bend

variable {k : Type w} [Field k] {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B]
  [MonoidalCategory B] [MonoidalPreadditive B] [MonoidalLinear k B] [LeftRigidCategory B]
  {ι : Type*} (V : ι → B)

variable (k) in
/-- Bending a row up is linear. -/
theorem MappingCylinder.isLinearMap_bendEquiv : ∀ {n m N : ℕ} (h : n + m = N) (X : Fin n → ι)
    (Y : Fin m → Bool × ι), IsLinearMap k (MappingCylinder.bendEquiv V h X Y)
  | 0, _, _, _, _, _ => ⟨fun _ _ => Preadditive.add_comp _ _ _ _ _ _,
      fun _ _ => Linear.smul_comp _ _ _ _ _ _⟩
  | n + 1, m, N, h, X, Y => by
    have key {A A' R S : B} [ExactPairing A' A] : IsLinearMap k (tensorLeftHomEquiv R A' A S) :=
      ⟨fun f g => by simp [tensorLeftHomEquiv], fun c f => by simp [tensorLeftHomEquiv]⟩
    have ih := isLinearMap_bendEquiv (show n + (m + 1) = N by omega) (fun i => X i.succ)
      (Fin.cons (false, X 0) Y)
    exact ⟨fun f g => (congrArg _ (key.map_add f g)).trans (ih.map_add _ _),
      fun c f => (congrArg _ (key.map_smul c f)).trans (ih.map_smul _ _)⟩

end Bend

variable {k : Type v} [Field k] [IsAlgClosed k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}
  {d : SphereDrawing P E} {left right : ℕ} {back : ∀ b, Fin (d.marks b).length → ℕ}
  {h : IsEquator d left right back}
  [LeftRigidCategory (regionProduct E d.regions).carrier] {D : k}
  (Z : RTTheory k (regionProduct E d.regions).twist D) (M : CGP.UnitBall.Model)

open DefectTQFT.RTDefect.MappingCylinder

omit [IsAlgClosed k] in
variable (d) in
/-- The passage to morphisms from the unit is linear. -/
theorem MappingCylinder.isLinearMap_equatorEquiv : IsLinearMap k (equatorEquiv d) := by
  have h := isLinearMap_bendEquiv k StrandLabel.obj rfl (d.strand false)
    fun i => (true, d.strand true i)
  have key {X Y Y' : (regionProduct E d.regions).carrier} (p : Y = Y') :
      IsLinearMap k fun g : X ⟶ Y => g ≫ eqToHom p :=
    ⟨fun _ _ => Preadditive.add_comp _ _ _ _ _ _, fun _ _ => Linear.smul_comp _ _ _ _ _ _⟩
  have h' := key (X := 𝟙_ _) (orderedTensor_eq_chargeObj fun i => endObj StrandLabel.obj (ends d i))
  exact ((h'.mk' _).comp (h.mk' _)).isLinear

omit [IsAlgClosed k] [LeftRigidCategory (regionProduct E d.regions).carrier] in
/-- Only the walls matter that are there. -/
theorem PointLabel.exists_of_back {left' right' : ℕ} {back' : ∀ b, Fin (d.marks b).length → ℕ}
    (h' : IsEquator d left' right' back')
    (hb : ∀ b i m, m < (d.around b i).length → (m < back b i ↔ m < back' b i)) (x : PointLabel h) :
    ∃ y : PointLabel h', y.hom = x.hom := by
  obtain ⟨f, ps, hf, hps⟩ := x
  have key {B : Type (v + 1)} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]
      (θ : 𝟭 B ≅ 𝟭 B) {r : Bool → ℕ} {X : ∀ b, Fin (r b) → B} {A : B} {s : 𝟙_ B ⟶ A ⊗ A}
      {back back' m n : ℕ} {b c : Bool} {i : Fin (r b)} {j : Fin (r c)}
      (h : m < back ↔ m < back') (a : A ⊗ X b i ⟶ X b i)
      (a' : A ⊗ X c j ⟶ X c j) :
      alongWall θ s back m n b c i j a a' = alongWall θ s back' m n b c i j a a' := by
    unfold alongWall
    rw [decide_eq_decide.2 h]
  refine ⟨⟨f, ps, hf, fun p => (hps p).trans ⟨?_, ?_⟩⟩, rfl⟩
  · rintro ⟨b, c, i, j, l, m, n, u, t, w, s, a, a', hu, ht, h₃, h₄, h₅, h₆, h₇, e⟩
    exact ⟨b, c, i, j, l, m, n, u, t, w, s, a, a', hu, ht, h₃, h₄, h₅, h₆, h₇,
      e.trans (key (X := fun b i => (d.strand b i).obj) _
        (hb b i m (List.getElem?_eq_some_iff.1 hu).1) a a')⟩
  · rintro ⟨b, c, i, j, l, m, n, u, t, w, s, a, a', hu, ht, h₃, h₄, h₅, h₆, h₇, e⟩
    exact ⟨b, c, i, j, l, m, n, u, t, w, s, a, a', hu, ht, h₃, h₄, h₅, h₆, h₇,
      e.trans (key (X := fun b i => (d.strand b i).obj) _
        (hb b i m (List.getElem?_eq_some_iff.1 hu).1).symm a a')⟩

omit [IsAlgClosed k] [LeftRigidCategory (regionProduct E d.regions).carrier] in
/-- The strands along all pieces of the walls do not change a label. -/
theorem PointLabel.prod_apply (x : PointLabel h) {ps : List (Module.End k _)}
    (hps : ∀ p, p ∈ ps ↔ IsPieceStrand h.toEquatorialSphere p) : ps.prod x.hom = x.hom := by
  have h₁ := prod_isPieceStrand hps
  obtain ⟨y, hy⟩ := x.exists_of_back h.toEquatorialSphere.isEquator fun b i m hm => by
    simp [EquatorialSphere.back, hm]
  obtain ⟨z, hz⟩ := (h₁.2 x.hom).2 (exists_label_iff_strand.1 ⟨y, hy⟩)
  rw [← hz]
  exact LinearMap.congr_fun h₁.1 z

/-- The mapping cylinder of a braid on the state of a morphism whose strands have been turned. -/
theorem strandState_cylinderMap {β : BraidGroup (size d.marks)}
    (hβ : ∀ i, ends d (BraidGroup.toPerm _ β i) = ends d i)
    (ρ : ∀ b i, (d.strand b i).obj ≅ (d.strand b i).obj)
    {g : (strandSphere d).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (strandSphere d).surface.carrier}
    {ψ : Z.obj (strandSphere d) ⟶ Z.obj (strandSphere d)} (hg : MovesLike β g)
    (hψ : IsCylinderOperator Z.map g ψ) (u) :
    ψ.hom (strandState Z M (orderedTensorHom (fun i => (ρ false i).inv) ≫ u ≫
        orderedTensorHom fun i => (ρ true i).hom)) = strandState Z M (cylinderMap hβ ρ u) := by
  let : RigidCategory (regionProduct E d.regions).carrier := {}
  obtain ⟨S, ⟨P⟩⟩ := BordismPresentation.GenusZero.exists_standardSphere (size d.marks)
  refine (map_rowState_of_movesLike (acts_half_twist Z M P)
    (fun i => congrArg (endObj StrandLabel.obj) (hβ i)) hg hψ _).trans ?_
  rw [strandState, cylinderMap, Equiv.apply_symm_apply]

/-- The map of the shell of a map of a decorated sphere on the labels of points. -/
theorem HasRibbonBraid.exists_isShellMap {f : d.sphere.Space ≃ₜ d.sphere.Space}
    {β : BraidGroup (size d.marks)} {π : Equiv.Perm (Puncture d.marks)} {r : Puncture d.marks → ℤ}
    (H : HasRibbonBraid h f β π r) (hf : f ∈ decoratedGroup d.sphere)
    {ρ : ∀ b i, (d.strand b i).obj ≅ (d.strand b i).obj}
    (hρ : ∀ b i, (d.strand b i).IsTurn (r ⟨b, i⟩) (ρ b i)) :
    ∃ φ, IsShellMap Z M h f φ ∧ ∀ x : PointLabel h, φ.hom (strandState Z M x.hom) =
      strandState Z M (cylinderMap (ends_toPerm (H.isSymmetry hf.1)) ρ x.hom) := by
  have hs := ends_toPerm (H.isSymmetry hf.1)
  obtain ⟨g, ψ, hg, hψ⟩ : ∃ (g : (strandSphere d).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (strandSphere d).surface.carrier) (ψ : Z.obj (strandSphere d) ⟶ Z.obj (strandSphere d)),
      MovesLike β g ∧ IsCylinderOperator Z.map g ψ :=
    let : RigidCategory (regionProduct E d.regions).carrier := {}
    exists_movesLike fun i => congrArg (endObj StrandLabel.obj) (hs i)
  obtain ⟨e, he⟩ : ∃ e : (𝟙_ _ ⟶ Anyon.chargeObj fun i => endObj StrandLabel.obj (ends d i)) ≃ₗ[k]
      Z.obj (strandSphere d), ∀ u, e u = rowState Z M _ u :=
    let : RigidCategory (regionProduct E d.regions).carrier := {}
    exists_rowState_equiv Z M _
  let q := (equatorEquiv d).toLinearEquiv (isLinearMap_equatorEquiv d)
  have hq (u) : q.trans e u = strandState Z M u := he _
  let ps := (finite_isPieceStrand h.toEquatorialSphere).toFinset.toList
  have hps (p) : p ∈ ps ↔ IsPieceStrand h.toEquatorialSphere p := by simp [ps]
  let T := Linear.leftComp k _ (orderedTensorHom fun i => (ρ false i).inv) ∘ₗ
    Linear.rightComp k _ (orderedTensorHom fun i => (ρ true i).hom) ∘ₗ ps.prod
  have hφ (u) : (ModuleCat.ofHom (ψ.hom ∘ₗ (q.trans e).toLinearMap ∘ₗ T ∘ₗ
      (q.trans e).symm.toLinearMap)).hom (strandState Z M u) = ψ.hom (strandState Z M (T u)) := by
    rw [← hq, ← hq]
    simp
  exact ⟨_, ⟨β, π, r, ρ, ps, g, ψ, H, hρ, hps, hg, hψ, hφ⟩, fun x => (hφ x.hom).trans (by
    rw [← strandState_cylinderMap Z M hs ρ hg hψ]
    exact congrArg (fun u => ψ.hom (strandState Z M (_ ≫ u ≫ _))) (x.prod_apply hps))⟩

/-- Different morphisms have different states. -/
theorem strandState_injective : Function.Injective (strandState (d := d) Z M) := fun u v h => by
  let : RigidCategory (regionProduct E d.regions).carrier := {}
  obtain ⟨e, he⟩ := exists_rowState_equiv Z M fun i => endObj StrandLabel.obj (ends d i)
  exact (equatorEquiv d).injective (e.injective ((he _).trans (h.trans (he _).symm)))

/-- Every vector of the sphere is the state of a morphism. -/
theorem strandState_surjective : Function.Surjective (strandState (d := d) Z M) := fun ψ => by
  let : RigidCategory (regionProduct E d.regions).carrier := {}
  obtain ⟨e, he⟩ := exists_rowState_equiv Z M fun i => endObj StrandLabel.obj (ends d i)
  exact ⟨(equatorEquiv d).symm (e.symm ψ), by
    rw [strandState, Equiv.apply_symm_apply, ← he, LinearEquiv.apply_symm_apply]⟩

omit [IsAlgClosed k] [LeftRigidCategory (regionProduct E d.regions).carrier] in
/-- Without punctures there is nothing to turn or to braid. -/
theorem PointLabel.isInvariant_of_size_eq_zero (x : PointLabel h) (hN : size d.marks = 0)
    (like : HasLikeWalls d.around d.sphere d.strand) : x.IsInvariant like := by
  have key {B : Type (v + 1)} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B] {Z : B} :
      ∀ {n m N : ℕ} (h : n + m = N) (_ : N = 0) {X : Fin n → B} {Y : Fin m → B}
        (c c' : ∀ i, 𝟙_ B ⟶ Z ⊗ X i) (z z' : ∀ i, Y i ⟶ Z)
        (f : orderedTensor X ⟶ orderedTensor Y) (β : BraidGroup N),
        bendLower h c (f ≫ colourUpper z) ≫ (BraidRep.rep Z N β).hom =
          bendLower h c' (f ≫ colourUpper z') := by
    intro n m N h hN X Y c c' z z' f β
    obtain rfl : n = 0 := by omega
    obtain rfl : m = 0 := by omega
    subst hN
    obtain rfl : c = c' := funext fun i => i.elim0
    obtain rfl : z = z' := funext fun i => i.elim0
    have := BraidGroup.subsingleton_of_le_one (Nat.zero_le 1)
    obtain rfl : β = 1 := Subsingleton.elim β 1
    rw [map_one]
    exact Category.comp_id _
  exact fun β π r _ ρ _ Z c z => key rfl hN _ _ _ _ x.hom β

/-- There are no labels of points in the data of regions, walls and lines. -/
instance : IsEmpty ((FurtherTheory.RTDefect.higherData P E).Label 0) :=
  inferInstanceAs (IsEmpty PEmpty)

/-- A drawn sphere as an object of the category of decorated bordisms. -/
def IsEquator.pointSphere (h : IsEquator d left right back) :
    FurtherTheory.PointSphere (FurtherTheory.RTDefect.higherData P E) :=
  have hd := isDefectSphere_sphere h.toEquatorialSphere
  ⟨⟨d.sphere, hd.1⟩, hd⟩

/-- The map `φ` is the map `Z(H)` of a bordism `H` from a decorated sphere to itself, the mapping
cylinder of a map `f` of the sphere.

The punctures on the walls belong to the drawing alone.  So `f` is first moved, by maps of this
kind, until it is a map `f'` that keeps the punctures. -/
def IsBordismMap (h : IsEquator d left right back) (H : h.pointSphere.1 ⟶ h.pointSphere.1)
    (φ : Z.obj (strandSphere d) ⟶ Z.obj (strandSphere d)) : Prop :=
  ∃ (f : d.sphere.Iso d.sphere) (f' : d.sphere.Space ≃ₜ d.sphere.Space),
    H = FurtherTheory.PointDefects.isoHom f ∧
      Homeomorph.IsotopicThrough (decoratedGroup d.sphere) f.toHomeomorph f' ∧
        IsShellMap Z M h f' φ

/-- **The invariant states of a decorated sphere** `Σ` are those that `Z(H)` fixes for every shell
`H`, the bordism that remains of the ball on `Σ` when its image under an embedding into itself is
removed. -/
theorem PointLabel.isInvariant_iff_isShell (x : PointLabel h)
    (like : HasLikeWalls d.around d.sphere d.strand) :
    x.IsInvariant like ↔ ∀ H, FurtherTheory.IsShell h.pointSphere H → ∀ φ, IsBordismMap Z M h H φ →
      φ.hom (strandState Z M x.hom) = strandState Z M x.hom := by
  constructor
  · rintro hx H - φ ⟨f, f', -, hf, β, π, r, ρ, ps, g, ψ, H, hρ, hps, hg, hψ, hu⟩
    have hs := H.isSymmetry hf.mem_right.1
    rw [hu, x.prod_apply hps, strandState_cylinderMap Z M (ends_toPerm hs) ρ hg hψ,
      (MappingCylinder.isInvariant_iff x like).1 hx β π r hs ρ hρ]
  · intro hx
    obtain hN | hN := Nat.eq_zero_or_pos (size d.marks)
    · exact x.isInvariant_of_size_eq_zero hN like
    refine (MappingCylinder.isInvariant_iff x like).2 fun β π r hs ρ hρ => ?_
    obtain ⟨f, H⟩ := hs.exists_iso (fun b i => ⟨ρ b i, hρ b i⟩) h hN
    have hf := toHomeomorph_mem_decoratedGroup f
    obtain ⟨φ, hφ, e⟩ := H.exists_isShellMap Z M hf hρ
    exact strandState_injective Z M ((e x).symm.trans
      (hx _ (ComplementaryLemmas.PointDefects.isShell_iff.2 ⟨f, rfl⟩) φ ⟨f, _, rfl, .refl hf, hφ⟩))

/-- **Every shell has a map** if the sphere has punctures. -/
theorem exists_isBordismMap (h : IsEquator d left right back) (hN : 0 < size d.marks)
    (like : HasLikeWalls d.around d.sphere d.strand) {H : h.pointSphere.1 ⟶ h.pointSphere.1}
    (hH : FurtherTheory.IsShell h.pointSphere H) : ∃ φ, IsBordismMap Z M h H φ := by
  obtain ⟨f, rfl⟩ := ComplementaryLemmas.PointDefects.isShell_iff.1 hH
  obtain ⟨f', β, π, r, hf, H, ρ, hρ⟩ := exists_isotopic_hasRibbonBraid h hN like f
  obtain ⟨φ, hφ, -⟩ := H.exists_isShellMap Z M hf.mem_right hρ
  exact ⟨φ, f, f', rfl, hf, hφ⟩

end DefectTQFT.RTDefect
