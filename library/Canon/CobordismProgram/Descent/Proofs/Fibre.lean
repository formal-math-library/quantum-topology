import Canon.CobordismProgram.Descent.Proofs.DiagonalSharp
import Canon.CobordismProgram.Descent.Proofs.KanExtension
import Canon.Lemmas.CobordismProgram.Bisimplicial.Diagonal
import Canon.Lemmas.CobordismProgram.Bisimplicial.Vertices
import Canon.Lemmas.HigherCat.HomotopyPullback
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.Lemmas.HigherCat.SegalComposition
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Yoneda

/-!
# Fibres of diagonals and homotopy fibres

The fibre of a sharp map is its homotopy fibre: extend the map over a Kan complex, replace it by a
Kan fibration and move from the point to a contractible space fibred over the base. In particular,
if a map of bisimplicial sets is a Kan fibration in each degree and its structure maps are weak
homotopy equivalences on fibres, its fibre in degree zero is the homotopy fibre of its diagonal.

## Main results

* `CobordismProgram.Descent.IsSharp.isWeakEquivalence_hoPullback_lift`
* `CobordismProgram.Bisimplicial.isWeakEquivalence_fibre_hoPullback`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
  HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen
open SSet (baseChange.complex baseChange.map)

namespace CobordismProgram.Descent

open HigherCat

variable {R B P X : SSet.{u}}

/-- Base change along a Kan fibration carries anodyne extensions to weak homotopy equivalences. -/
theorem isWeakEquivalence_map_of_anodyne {B : SSet.{u}} {Q : SSet.{u}} (t : Q ⟶ B) [Fibration t]
    {π : P ⟶ B} {π' : X ⟶ B} (i : X ⟶ P) (h : i ≫ π = π') (hi : SSet.anodyneExtensions i) :
    IsWeakEquivalence (baseChange.map t i h) := by
  have : Mono i := Canon.mono_of_anodyneExtensions hi
  refine (isWeakEquivalence_of_bijective _ (swap_bijective t π)).of_comp_right ?_
  rw [show baseChange.map t i h ≫ swap t π = swap t π' ≫ reindex i h t from rfl]
  exact (isWeakEquivalence_of_bijective _ (swap_bijective t π')).comp
    ((isSharp_of_fibration t).isWeakEquivalence_reindex_of_anodyne i h hi)

/-- A sharp map and a Kan fibration replacing it over a Kan complex have weakly equivalent
fibres. -/
theorem IsSharp.isWeakEquivalence_map_fibre {q : R ⟶ B} (hq : IsSharp q) (b : Δ[0] ⟶ B)
    {r : P ⟶ B} [Fibration r] (i : R ⟶ P) (h : i ≫ r = q) (hi : SSet.anodyneExtensions i) :
    IsWeakEquivalence (baseChange.map b i h) := by
  obtain ⟨Q, s, t, hst, hs, ht⟩ := exists_anodyne_fibration b
  have : Mono s := Canon.mono_of_anodyneExtensions hs
  refine ((isSharp_of_fibration r).isWeakEquivalence_reindex_of_anodyne s hst hs).of_comp_right ?_
  rw [show baseChange.map b i h ≫ reindex s hst r =
    reindex s hst q ≫ baseChange.map t i h from rfl]
  exact (hq.isWeakEquivalence_reindex_of_anodyne s hst hs).comp
    (isWeakEquivalence_map_of_anodyne t i h hi)

/-- **The fibre of a sharp map is its homotopy fibre**, computed in any replacement of the map by a
map of Kan complexes. -/
theorem IsSharp.isWeakEquivalence_hoPullback_lift {q : R ⟶ B} (hq : IsSharp q) (b : Δ[0] ⟶ B)
    {E' B' : SSet.{u}} [SSet.KanComplex E'] [SSet.KanComplex B'] {i : R ⟶ E'}
    (hi : IsWeakEquivalence i) {j : B ⟶ B'} (hj : IsWeakEquivalence j) {f : E' ⟶ B'}
    (w : i ≫ f = q ≫ j) :
    IsWeakEquivalence (hoPullback.lift (a := toSource b q ≫ i) (b := Descent.toBase b q) (f := f)
      (g := b ≫ j) (by rw [Category.assoc, w, ← Category.assoc, (isPullback b q).w,
        Category.assoc])) := by
  obtain ⟨K, R', j₀, k₀, q', w₀, hK, hq', hext⟩ := hq.exists_isExtension_kanComplex
  obtain ⟨P, i₁, r, hir, hi₁, hr⟩ := exists_anodyne_fibration q'
  have : SSet.KanComplex P := kanComplex_of_fibration r
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have hg : b ≫ j₀ = 𝟙 (Δ[0] : SSet.{u}) ≫ b ≫ j₀ := (Category.id_comp _).symm
  have hwb : (toSource b q ≫ k₀ ≫ i₁) ≫ r = (Descent.toBase b q ≫ 𝟙 _) ≫ b ≫ j₀ := by
    rw [Category.assoc, Category.assoc, hir, w₀, Category.comp_id, ← Category.assoc,
      (isPullback b q).w, Category.assoc]
  have h₁ : IsWeakEquivalence (hoPullback.lift hwb) := by
    have hφ : IsWeakEquivalence
        (pairMap k₀ j₀ w₀ b ≫ baseChange.map (b ≫ j₀) i₁ hir) :=
      (hext.pair b).comp (hq'.isWeakEquivalence_map_fibre (b ≫ j₀) i₁ hir hi₁)
    have hl := isWeakEquivalence_hoPullback_lift_of_fibration_fst (isPullback (b ≫ j₀) r)
    convert hφ.comp hl using 1
    rw [hoPullback.comp_lift]
    exact hoPullback.lift_congr _ rfl rfl
  have hwb' : (toSource b q ≫ i) ≫ f = (Descent.toBase b q ≫ 𝟙 _) ≫ b ≫ j := by
    rw [Category.assoc, w, Category.comp_id, ← Category.assoc, (isPullback b q).w, Category.assoc]
  have h₂ := (isWeakEquivalence_hoPullback_lift_iff_of_replacements (isPullback b q).w
    (hext.total.comp (IsWeakEquivalence.of_anodyneExtensions hi₁)) (isWeakEquivalence_id _)
        hext.base
    (by rw [Category.assoc, hir, w₀]) hg hi (isWeakEquivalence_id _) hj w.symm
    (Category.id_comp _).symm hwb hwb').1 h₁
  convert h₂ using 1
  exact hoPullback.lift_congr _ rfl (Category.comp_id _).symm

end CobordismProgram.Descent

namespace CobordismProgram.Bisimplicial

open HigherCat Descent

variable {E B : SimplexCategoryᵒᵖ ⥤ SSet.{u}}

variable (p : E ⟶ B) (b : Δ[0] ⟶ B.obj (op ⦋0⦌))

/-- The fibre in degree zero maps to the fibre of the diagonal. -/
def fibreToDiag :
    (baseChange.complex b (p.app (op ⦋0⦌)) : SSet.{u}) ⟶
      baseChange.complex (b ≫ vertexToDiag B) (diag.map p) :=
  pairMap (vertexToDiag E) (vertexToDiag B) (vertexToDiag_naturality p) b

/-- The bisimplicial set of the fibres over the degeneracies of a vertex. -/
noncomputable def fibres : SimplexCategoryᵒᵖ ⥤ SSet.{u} where
  obj a := baseChange.complex (b ≫ B.map (fromZero a)) (p.app a)
  map {a a'} f := fibreMap p f (by
    rw [Category.assoc, ← B.map_comp]
    exact congrArg (fun g ↦ b ≫ B.map g)
      (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)))
  map_id a := by
    ext l ⟨⟨e, t⟩, he⟩
    refine Subtype.ext (Prod.ext ?_ rfl)
    change (E.map (𝟙 a)).app l e = e
    rw [E.map_id]
    rfl
  map_comp f g := by
    ext l ⟨⟨e, t⟩, he⟩
    refine Subtype.ext (Prod.ext ?_ rfl)
    change (E.map (f ≫ g)).app l e = (E.map g).app l ((E.map f).app l e)
    rw [E.map_comp]
    rfl

/-- When the structure maps are weak homotopy equivalences on fibres, so is the map from the fibre
in degree zero to the fibre of the diagonal. -/
theorem isWeakEquivalence_fibreToDiag
    (hp : ∀ {a a' : SimplexCategoryᵒᵖ} (θ : a ⟶ a') (b : Δ[0] ⟶ B.obj a),
      IsWeakEquivalence (fibreMap p θ (rfl : b ≫ B.map θ = _))) :
    IsWeakEquivalence (fibreToDiag p b) := by
  let C : SimplexCategoryᵒᵖ ⥤ SSet.{u} :=
    (Functor.const _).obj (baseChange.complex b (p.app (op ⦋0⦌)) : SSet.{u})
  let H : C ⟶ fibres p b :=
    { app := fun a ↦ fibreMap p (fromZero a) rfl
      naturality := fun a a' f ↦ by
        ext l ⟨⟨e, t⟩, he⟩
        refine Subtype.ext (Prod.ext ?_ rfl)
        change (E.map (fromZero a')).app l e = (E.map f).app l ((E.map (fromZero a)).app l e)
        rw [show fromZero a' = fromZero a ≫ f from
          Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _), E.map_comp]
        rfl }
  let e₁ : (baseChange.complex b (p.app (op ⦋0⦌)) : SSet.{u}) ⟶ diag.obj C :=
    { app := fun l ↦ ↾fun z ↦ z
      naturality := fun _ _ _ ↦ rfl }
  let e₂ : diag.obj (fibres p b) ⟶
      (baseChange.complex (b ≫ vertexToDiag B) (diag.map p) : SSet.{u}) :=
    { app := fun l ↦ ↾fun z ↦ ⟨z.1, z.2⟩
      naturality := fun l l' f ↦ by
        ext z
        exact Subtype.ext (Prod.ext rfl rfl) }
  rw [show fibreToDiag p b = e₁ ≫ diag.map H ≫ e₂ from rfl]
  exact (isWeakEquivalence_of_bijective e₁ fun _ ↦ Function.bijective_id).comp
    ((isWeakEquivalence_diag_map H fun a ↦ hp _ b).comp
      (isWeakEquivalence_of_bijective e₂ fun _ ↦ ⟨fun _ _ e ↦ Subtype.ext (congrArg Subtype.val e),
        fun z ↦ ⟨⟨z.1, z.2⟩, rfl⟩⟩))

/-- The structure maps on fibres, written with base changes. -/
theorem isWeakEquivalence_fibreMap_of_pullback_map {a a' : SimplexCategoryᵒᵖ} (θ : a ⟶ a')
    (b : Δ[0] ⟶ B.obj a) {h₁ : p.app a ≫ B.map θ = E.map θ ≫ p.app a'}
    {h₂ : b ≫ B.map θ = 𝟙 _ ≫ b ≫ B.map θ}
    (h : IsWeakEquivalence
      (pullback.map (p.app a) b (p.app a') (b ≫ B.map θ) (E.map θ) (𝟙 _) (B.map θ) h₁ h₂)) :
    IsWeakEquivalence (fibreMap p θ (rfl : b ≫ B.map θ = _)) := by
  let e := (isPullback b (p.app a)).isoPullback
  let e' := (isPullback (b ≫ B.map θ) (p.app a')).isoPullback
  refine (isWeakEquivalence_of_isIso e'.hom).of_comp_right ?_
  convert (isWeakEquivalence_of_isIso e.hom).comp h using 1
  apply pullback.hom_ext <;> simp only [e, e', Category.assoc, IsPullback.isoPullback_hom_fst,
    IsPullback.isoPullback_hom_snd, pullback.map, pullback.lift_fst, pullback.lift_snd,
    IsPullback.isoPullback_hom_fst_assoc, Category.comp_id]
  all_goals rfl

/-- **The fibre in degree zero of a cartesian fibration of bisimplicial sets is the homotopy fibre
of its diagonal.** Let `p` be a Kan fibration in each degree whose structure maps are weak homotopy
equivalences on fibres. For any replacement of the diagonal of `p` by a map of Kan complexes the
comparison map from a fibre in degree zero into the homotopy fibre is a weak homotopy
equivalence. -/
theorem isWeakEquivalence_fibre_hoPullback (hp : ∀ a, Fibration (p.app a))
    (hp' : ∀ {a a' : SimplexCategoryᵒᵖ} (θ : a ⟶ a') (b : Δ[0] ⟶ B.obj a),
      IsWeakEquivalence (pullback.map (p.app a) b (p.app a') (b ≫ B.map θ) (E.map θ) (𝟙 _)
        (B.map θ) (p.naturality θ).symm (Category.id_comp _).symm))
    {E' B' : SSet.{u}} [SSet.KanComplex E'] [SSet.KanComplex B'] {i : diag.obj E ⟶ E'}
    (hi : IsWeakEquivalence i) {j : diag.obj B ⟶ B'} (hj : IsWeakEquivalence j) {f : E' ⟶ B'}
    (w : i ≫ f = diag.map p ≫ j) :
    IsWeakEquivalence (hoPullback.lift
      (a := pullback.fst (p.app (op ⦋0⦌)) b ≫ vertexToDiag E ≫ i)
      (b := pullback.snd (p.app (op ⦋0⦌)) b) (f := f) (g := b ≫ vertexToDiag B ≫ j) (by
        have e : vertexToDiag E ≫ diag.map p ≫ j = p.app (op ⦋0⦌) ≫ vertexToDiag B ≫ j := by
          rw [← Category.assoc, vertexToDiag_naturality, Category.assoc]
        rw [Category.assoc, Category.assoc, w, e, pullback.condition_assoc])) := by
  have hfib : ∀ {a a' : SimplexCategoryᵒᵖ} (θ : a ⟶ a') (c : Δ[0] ⟶ B.obj a),
      IsWeakEquivalence (fibreMap p θ (rfl : c ≫ B.map θ = _)) := fun θ c ↦
    isWeakEquivalence_fibreMap_of_pullback_map p θ c (hp' θ c)
  have := hp
  let b' := b ≫ vertexToDiag B
  have key : ∀ (g : Δ[0] ⟶ B'), b' ≫ j = g → ∀ w', IsWeakEquivalence (hoPullback.lift
      (a := toSource b' (diag.map p) ≫ i) (b := Descent.toBase b' (diag.map p)) (f := f) (g := g)
      w') := by
    rintro _ rfl _
    exact (isSharp_diag_map p hfib).isWeakEquivalence_hoPullback_lift b' hi hj w
  let e := (Descent.isPullback b (p.app (op ⦋0⦌))).isoPullback
  refine (isWeakEquivalence_of_isIso e.hom).of_comp_left ?_
  convert (isWeakEquivalence_fibreToDiag p b hfib).comp
    (key (b ≫ vertexToDiag B ≫ j) (Category.assoc _ _ _) (by
      rw [Category.assoc, w, ← Category.assoc, (Descent.isPullback b' (diag.map p)).w,
        Category.assoc, Category.assoc])) using 1
  rw [hoPullback.comp_lift, hoPullback.comp_lift]
  refine hoPullback.lift_congr _ ?_ ?_
  · rw [IsPullback.isoPullback_hom_fst_assoc]
    rfl
  · rw [IsPullback.isoPullback_hom_snd]
    rfl

end CobordismProgram.Bisimplicial
