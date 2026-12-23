import Canon.CobordismProgram.Descent.Proofs.Fibre
import Canon.CobordismProgram.InvertibleTheories.Proofs.Segal.PathObject
import Canon.Lemmas.HigherCat.SegalComposition

/-!
# The path fibration of the bar construction

The path object of a grouplike special Γ-space, resolved degreewise by Kan fibrations over the
bar construction, has weak equivalences as maps of fibres, so its diagonal is sharp over the
diagonal of the bar construction. As it is contractible, `G⟨1⟩` is the homotopy fibre over the
base point of a map from a contractible Kan complex to any Kan replacement of the bar
construction.

## Main definitions

* `CobordismProgram.Segal.resolution`, `CobordismProgram.Segal.toResolution`,
  `CobordismProgram.Segal.resolutionProj`: the degreewise resolution of the path object.

## Main results

* `CobordismProgram.Segal.isWeakEquivalence_map_of_isSharp`
* `CobordismProgram.Segal.IsGrouplikeSpecial.exists_path_fibration`
-/

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra HigherCat HigherCat.SegalGamma

open scoped SSet.modelCategoryQuillen
open SSet (baseChange.complex baseChange.map)
open CobordismProgram.Descent (IsSharp toSource toBase isPullback fibreMap pairMap)

noncomputable section

namespace CobordismProgram.Segal

/-- The first projection of a product is sharp. -/
theorem isSharp_fst (B M : SSet.{0}) : IsSharp (fst B M) :=
  (Descent.isSharp_snd M B).of_bijective (β_ M B).hom (by simp)
    fun _ => (Equiv.prodComm _ _).bijective

/-- A weak equivalence between sharp maps is a weak equivalence on fibres. -/
theorem isWeakEquivalence_map_of_isSharp {X Y B : SSet.{0}} {h : X ⟶ Y} {π : Y ⟶ B}
    (hX : IsSharp (h ≫ π)) (hY : IsSharp π) (hh : IsWeakEquivalence h) (b : Δ[0] ⟶ B) :
    IsWeakEquivalence (baseChange.map b (π := h ≫ π) (π' := π) h rfl) := by
  let j := kanReplacementUnit.app B
  obtain ⟨P, i, f, hif, hi, hf⟩ := exists_anodyne_fibration (π ≫ j)
  have : SSet.KanComplex P := kanComplex_of_fibration f
  have hi' := IsWeakEquivalence.of_anodyneExtensions hi
  have hj : IsWeakEquivalence j := isWeakEquivalence_kanReplacementUnit_app B
  refine (hY.isWeakEquivalence_hoPullback_lift b hi' hj hif).of_comp_right ?_
  convert hX.isWeakEquivalence_hoPullback_lift b (hh.comp hi') hj
    (show (h ≫ i) ≫ f = (h ≫ π) ≫ j by rw [Category.assoc, hif, Category.assoc]) using 1
  rw [hoPullback.comp_lift]
  exact hoPullback.lift_congr _ rfl rfl

variable (G : SegalGamma ⥤ SSet.{0})

/-- The degrees of the projection of the path object, as arrows. -/
def projArrows : SimplexCategoryᵒᵖ ⥤ Arrow SSet.{0} where
  obj a := Arrow.mk ((proj G).app a)
  map θ := Arrow.homMk ((pathObject G).map θ) ((bar G).map θ) ((proj G).naturality θ)
  map_id a := Arrow.hom_ext _ _ ((pathObject G).map_id a) ((bar G).map_id a)
  map_comp f g := Arrow.hom_ext _ _ ((pathObject G).map_comp f g) ((bar G).map_comp f g)

/-- The functorial factorisations used to resolve. -/
abbrev anodyneFactorization :=
  MorphismProperty.functorialFactorizationData SSet.modelCategoryQuillen.J.{0}.rlp.llp
    SSet.modelCategoryQuillen.J.{0}.rlp

/-- The degreewise resolution of the path object over the bar construction. -/
def resolution : SimplexCategoryᵒᵖ ⥤ SSet.{0} :=
  projArrows G ⋙ anodyneFactorization.Z

/-- The map of the path object to its resolution. -/
def toResolution : pathObject G ⟶ resolution G :=
  Functor.whiskerLeft (projArrows G) anodyneFactorization.i

/-- The resolved projection. -/
def resolutionProj : resolution G ⟶ bar G :=
  Functor.whiskerLeft (projArrows G) anodyneFactorization.p

/-- The resolution factors the projection. -/
theorem toResolution_proj : toResolution G ≫ resolutionProj G = proj G := by
  refine NatTrans.ext (funext fun a => ?_)
  exact anodyneFactorization.fac_app

instance fibration_resolutionProj_app (a : SimplexCategoryᵒᵖ) :
    Fibration ((resolutionProj G).app a) :=
  (fibration_iff _).2 (anodyneFactorization.hp ((projArrows G).obj a))

/-- The map to the resolution is a weak equivalence in each degree. -/
theorem isWeakEquivalence_toResolution_app (a : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence ((toResolution G).app a) :=
  IsWeakEquivalence.of_anodyneExtensions (anodyneFactorization.hi ((projArrows G).obj a))

variable {G}
variable (hG : IsGrouplikeSpecial G)
  (hG₀ : ∀ k, Subsingleton ((G.obj ((0 : ℕ) : SegalGamma)).obj k))

include hG hG₀ in
/-- The structure maps of the resolution are weak equivalences on fibres. -/
theorem isWeakEquivalence_fibreMap_resolution {a a' : SimplexCategoryᵒᵖ} (θ : a ⟶ a')
    (b : Δ[0] ⟶ (bar G).obj a) :
    IsWeakEquivalence (fibreMap (resolutionProj G) θ (rfl : b ≫ (bar G).map θ = _)) := by
  -- the fibre over any point maps by a weak equivalence to degree zero along any vertex
  have key : ∀ {c : SimplexCategoryᵒᵖ} (φ : c ⟶ op ⦋0⦌) (d : Δ[0] ⟶ (bar G).obj c),
      IsWeakEquivalence (toSource d ((resolutionProj G).app c) ≫ (resolution G).map φ) := by
    intro c φ d
    let h := lift ((resolutionProj G).app c) ((resolution G).map φ)
    have hh : IsWeakEquivalence h := by
      refine (isWeakEquivalence_toResolution_app G c).of_comp_left ?_
      have e : (toResolution G).app c ≫ h =
          lift ((proj G).app c) ((pathObject G).map φ) ≫
            (bar G).obj c ◁ (toResolution G).app (op ⦋0⦌) := by
        rw [comp_lift, lift_whiskerLeft, ← NatTrans.comp_app, toResolution_proj]
        exact congrArg (lift _) ((toResolution G).naturality φ).symm
      rw [e]
      exact (hG.isWeakEquivalence_lift_proj φ).comp
        ((isWeakEquivalence_toResolution_app G _).tensor_left _)
    have hπ : h ≫ fst _ _ = (resolutionProj G).app c := lift_fst _ _
    have hb : IsWeakEquivalence (baseChange.map d h hπ) := by
      have := isWeakEquivalence_map_of_isSharp (h := h) (π := fst _ _)
        (hπ.symm ▸ Descent.isSharp_of_fibration _) (isSharp_fst _ _) hh d
      generalize hπ' : (resolutionProj G).app c = r at hπ
      subst hπ
      exact this
    have hψ : IsWeakEquivalence (toSource d (fst ((bar G).obj c) ((resolution G).obj (op ⦋0⦌))) ≫
        snd _ _) :=
      Descent.isWeakEquivalence_of_bijective _ fun l =>
        ⟨fun ⟨⟨⟨y, z⟩, t⟩, hy⟩ ⟨⟨⟨y', z'⟩, t'⟩, hy'⟩ e => by
          obtain rfl : t = t' := SSet.stdSimplex.objEquiv.injective
            (SimplexCategory.isTerminalZero.hom_ext _ _)
          obtain rfl : z = z' := e
          obtain rfl : y = y' := (show y = d.app l t from hy).trans
            (show y' = d.app l t from hy').symm
          rfl,
        fun z => ⟨⟨((d.app l (SSet.stdSimplex.objEquiv.symm
          (SimplexCategory.isTerminalZero.from l.unop)), z), _), rfl⟩, rfl⟩⟩
    exact hb.comp hψ
  let φ : a' ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ a'.unop 0).op
  have hbij : IsWeakEquivalence
      (toSource ((b ≫ (bar G).map θ) ≫ (bar G).map φ) ((resolutionProj G).app (op ⦋0⦌))) :=
    Descent.isWeakEquivalence_of_bijective _ fun l =>
      ⟨fun ⟨⟨x, t⟩, _⟩ ⟨⟨x', t'⟩, _⟩ e => Subtype.ext (Prod.ext e
        (SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _))),
      fun x => ⟨⟨(x, SSet.stdSimplex.objEquiv.symm (SimplexCategory.isTerminalZero.from l.unop)),
        @Subsingleton.elim _ (hG₀ l) _ _⟩, rfl⟩⟩
  have h' : IsWeakEquivalence (fibreMap (resolutionProj G) φ
      (rfl : (b ≫ (bar G).map θ) ≫ (bar G).map φ = _)) :=
    hbij.of_comp_right (key φ (b ≫ (bar G).map θ))
  refine (h'.comp hbij).of_comp_right ?_
  convert key (θ ≫ φ) b using 1
  rw [Functor.map_comp]
  rfl

include hG hG₀ in
/-- **The path fibration of the bar construction.** For a map `g` to a Kan complex that is a weak
equivalence, `G⟨1⟩` is the homotopy fibre over the base point of a fibration from a contractible
Kan complex, compatibly with the inclusion in the path object. -/
theorem IsGrouplikeSpecial.exists_path_fibration (z₀ : (G.obj ((0 : ℕ) : SegalGamma)) _⦋0⦌)
    {Y : SSet.{0}} [SSet.KanComplex Y] (g : Bisimplicial.diag.obj (bar G) ⟶ Y)
    (hg : IsWeakEquivalence g) :
    ∃ (P : SSet.{0}) (_ : SSet.KanComplex P) (i : Bisimplicial.diag.obj (pathObject G) ⟶ P)
      (f : P ⟶ Y) (_ : i ≫ f = Bisimplicial.diag.map (proj G) ≫ g),
      IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from P) ∧
      ∃ w' : SSet.stdSimplex.isTerminalObj₀.from (G.obj ((1 : ℕ) : SegalGamma)) ≫ barBase z₀ ≫ g =
          (incl G ≫ i) ≫ f,
        IsWeakEquivalence (hoPullback.lift w') := by
  let p := resolutionProj G
  obtain ⟨P, i, f, hif, hi, hf⟩ := exists_anodyne_fibration (Bisimplicial.diag.map p ≫ g)
  have : SSet.KanComplex P := kanComplex_of_fibration f
  have hi' := IsWeakEquivalence.of_anodyneExtensions hi
  let r := Bisimplicial.diag.map (toResolution G)
  have hr : IsWeakEquivalence r :=
    Bisimplicial.isWeakEquivalence_diag_map _ (isWeakEquivalence_toResolution_app G)
  have hP : IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from P) := by
    refine (hr.comp hi').of_comp_left ?_
    rw [SSet.stdSimplex.isTerminalObj₀.hom_ext ((r ≫ i) ≫ SSet.stdSimplex.isTerminalObj₀.from P)
      (SSet.stdSimplex.isTerminalObj₀.from _)]
    exact isWeakEquivalence_toPoint_pathObject hG₀ z₀
  have hq : IsSharp (Bisimplicial.diag.map p) :=
    Descent.isSharp_diag_map p fun θ b => isWeakEquivalence_fibreMap_resolution hG hG₀ θ b
  let b₀ : Δ[0] ⟶ (bar G).obj (op ⦋0⦌) := SSet.yonedaEquiv.symm z₀
  have hb₀ : b₀ ≫ Bisimplicial.vertexToDiag (bar G) = barBase z₀ := by
    ext k t
    exact congrArg (((bar G).map (Bisimplicial.fromZero k)).app k)
      (@Subsingleton.elim _ (hG₀ k) _ _)
  let b' := b₀ ≫ Bisimplicial.vertexToDiag (bar G)
  -- the fibre of the diagonal maps to the fibre of the fibration by a weak equivalence
  let φ := pairMap i g hif b'
  have hφ : IsWeakEquivalence φ := by
    refine (isWeakEquivalence_hoPullback_lift_of_fibration_fst
      (isPullback (b' ≫ g) f)).of_comp_right ?_
    convert hq.isWeakEquivalence_hoPullback_lift b' hi' hg hif using 1
    rw [hoPullback.comp_lift]
    exact hoPullback.lift_congr _ rfl rfl
  have hfib : IsWeakEquivalence (Bisimplicial.fibreToDiag p b₀) :=
    Bisimplicial.isWeakEquivalence_fibreToDiag p b₀
      fun θ b => isWeakEquivalence_fibreMap_resolution hG hG₀ θ b
  have : IsIso (toSource b₀ (p.app (op ⦋0⦌))) := Descent.isIso_of_bijective _ fun l =>
    ⟨fun ⟨⟨x, t⟩, _⟩ ⟨⟨x', t'⟩, _⟩ e => Subtype.ext (Prod.ext e
      (SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _))),
    fun x => ⟨⟨(x, SSet.stdSimplex.objEquiv.symm (SimplexCategory.isTerminalZero.from l.unop)),
      @Subsingleton.elim _ (hG₀ l) _ _⟩, rfl⟩⟩
  let s := (toResolution G).app (op ⦋0⦌) ≫ inv (toSource b₀ (p.app (op ⦋0⦌)))
  have hs : IsWeakEquivalence s :=
    (isWeakEquivalence_toResolution_app G _).comp (isWeakEquivalence_of_isIso _)
  have w₀ : r ≫ Bisimplicial.diag.map p = Bisimplicial.diag.map (proj G) := by
    rw [← Functor.map_comp, toResolution_proj]
  refine ⟨P, inferInstance, r ≫ i, f, ?_, hP, ?_⟩
  · rw [Category.assoc, hif, ← Category.assoc, w₀]
  have htot := (hs.comp hfib).comp (hφ.comp
    (isWeakEquivalence_hoPullback_lift_of_isPullback (isPullback (b' ≫ g) f)))
  have hsnd : (((s ≫ Bisimplicial.fibreToDiag p b₀) ≫ φ) ≫ toSource (b' ≫ g) f) =
      incl G ≫ r ≫ i := by
    have e : ∀ z, Bisimplicial.fibreToDiag p b₀ ≫ φ ≫ toSource (b' ≫ g) f = z →
        toSource b₀ (p.app (op ⦋0⦌)) ≫ Bisimplicial.vertexToDiag (resolution G) ≫ i = z :=
      fun z hz => hz
    have e' := e _ rfl
    simp only [Category.assoc] at e' ⊢
    rw [← e']
    simp only [s, Category.assoc]
    rw [IsIso.inv_hom_id_assoc]
    ext l x
    exact congrArg (i.app l) (ConcreteCategory.congr_hom
      (NatTrans.congr_app ((toResolution G).naturality (Bisimplicial.fromZero l)) l) x).symm
  have hfst : SSet.stdSimplex.isTerminalObj₀.from (G.obj ((1 : ℕ) : SegalGamma)) =
      ((s ≫ Bisimplicial.fibreToDiag p b₀) ≫ φ) ≫ toBase (b' ≫ g) f :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have key : ∀ (ℓ : Δ[0] ⟶ Y), b' ≫ g = ℓ → ∀ w',
      IsWeakEquivalence (hoPullback.lift
        (a := SSet.stdSimplex.isTerminalObj₀.from (G.obj ((1 : ℕ) : SegalGamma)))
        (b := incl G ≫ r ≫ i) (f := ℓ) (g := f) w') := by
    rintro _ rfl w'
    refine Eq.mpr (congrArg IsWeakEquivalence ?_) htot
    refine Eq.symm ((Category.assoc _ _ _).symm.trans ?_)
    rw [hoPullback.comp_lift]
    exact (hoPullback.lift_congr _ hfst hsnd.symm).symm
  refine ⟨?_, key _ (congrArg (· ≫ g) hb₀) _⟩
  have e := congrArg (((s ≫ Bisimplicial.fibreToDiag p b₀) ≫ φ) ≫ ·)
    (isPullback (b' ≫ g) f).w
  rw [← hb₀, hfst, ← hsnd]
  simp only [Category.assoc, b'] at e ⊢
  exact e.symm

end CobordismProgram.Segal
