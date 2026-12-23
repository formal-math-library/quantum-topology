import Canon.Bridge.Proofs.InfinityCat.FreeSections.CompactSection
import Canon.Bridge.Proofs.InfinityCat.FreeSections.SimplexFree
import Canon.Lemmas.CategoryTheory.FiberedCategory.PairingTransport
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.TwistDetection
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.TwistPairing
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.CoherentSystem

/-!
# Vanishing of maps of values from twists of the source

Let `p` be a family of stable presentable infinity-categories over the semisimplices and let a
stable infinity-category `C` map fully faithfully to its sections with colimit preserving values.
Let the objects `z a` be twists of `x` by a system exhausting the functions pushed forward from
the point of an admissible nerve: they come with evaluations of the elements and forms with the
transition maps as sums of composites.  If nothing maps from the twists to the translates of an
object, then nothing maps from the value of `x` at the point to its values there.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Proposition 9.2.6.

## Main results

* `InfinityCat.FreeSections.subsingleton_value_of_twisted_sections`
-/

universe w w' u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo mapHo_comp)
open DerivedGeometry.SupportConditions (IsAdmissible NerveModule)
open DerivedGeometry.SupportConditions.NerveModule (IsCartesian eval transition)
open InfinityFoundations
open FintypeCat (point appendRight inlHom ofSimplex)

noncomputable section

namespace InfinityCat.FreeSections

variable {B : Type u} [Category.{0} B] {X : SSet.{u}} {p : X ⟶ nerve B} [InnerFibration p]
  (hp : IsCoCartesianFibration p)
  (hfib : ∀ s, ∃ _ : (fibre p s : SSet.{u}).Quasicategory,
    IsPresentable.{w} (fibre p s : SSet.{u}))
  (hF : ∀ (s t : (nerve B) _⦋0⦌) (f : Edge s t) (T : (fibre p s : SSet.{u}) ⟶ fibre p t),
    IsAssociatedFunctor p f T → SSet.PreservesSmallColimits.{w} T)
  {C : SSet.{u}} [Quasicategory C] (v : C ⟶ (sectionsIn p Set.univ : SSet.{u}))
  (hvc : ∀ b, SSet.PreservesSmallColimits.{w} (v ≫ value p Set.univ b))
  [UnivLE.{w, u}] [Quasicategory (sectionsIn p Set.univ : SSet.{u})]
  [∀ b, Preadditive ((truncation 2).obj
    (fibre p (nerveEquiv.symm b) : SSet.{u})).HomotopyCategory]

include hp hfib hF hvc in
/-- **Vanishing from twists.** -/
theorem subsingleton_value_of_twisted_sections
    (hst : ∀ s, IsStableCategory (fibre p s : SSet.{u}))
    (Δ : SemiSimplexCategory ⥤ B) [Δ.Full] [Δ.Faithful] (hΔ : ∀ b, ∃ n : ℕ, Δ.obj ⦋n⦌ₛ = b)
    (hfin : ∀ (n : ℕ) d, Finite (Δ.obj ⦋n⦌ₛ ⟶ d))
    (hC : IsStableCategory C) (hcC : HasColimitsOfShape (Λ[2, 0] : SSet.{u}) C)
    (hv : SSet.Quasicategory.IsFullyFaithful v) {x : C _⦋0⦌}
    (hx : ∀ {d e : B} (θ : d ⟶ e),
      IsCoCartesianEdge p (((homVertexEquiv _ X).symm (v.app _ x).1).app _ (nerve.edgeMk θ).edge))
    {U : FintypeCat.{0} ⥤ CommRingCat.{w'}} {d₀ : ℕ} (hU : IsAdmissible U d₀)
    {ι : Type w'} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] (V : ι ⥤ NerveModule U)
    (hV : ∀ a (S : FintypeCat.{0}), S → Module.FinitePresentation (U.obj S) ((eval U S).obj (V.obj a)))
    (π : ∀ a (S : FintypeCat.{0}), (eval U S).obj (V.obj a) →+ U.obj ((appendRight point).obj S))
    (hπ : ∀ a S (r : U.obj S) t, π a S (r • t) = U.map (inlHom S point) r * π a S t)
    (hπθ : ∀ a {S S' : FintypeCat.{0}} (f : S ⟶ S') t,
      π a S' (transition (V.obj a) f t) = U.map ((appendRight point).map f) (π a S t))
    (hπt : ∀ {a b} (h : a ≤ b) S t, π b S ((eval U S).map (V.map (homOfLE h)) t) = π a S t)
    (hinj : ∀ a S, Function.Injective (π a S))
    (hunion : ∀ (S : FintypeCat.{0}), S → ∀ c, ∃ a t, π a S t = c)
    (z : ι → C _⦋0⦌)
    (hz : ∀ a {d e : B} (θ : d ⟶ e), IsCoCartesianEdge p
      (((homVertexEquiv _ X).symm (v.app _ (z a)).1).app _ (nerve.edgeMk θ).edge))
    (zmap : ∀ {a b : ι}, a ≤ b → (hoObj (z b) ⟶ hoObj (z a)))
    (hzid : ∀ a, zmap (le_refl a) = 𝟙 _)
    (hzcomp : ∀ {a b c} (h : a ≤ b) (h' : b ≤ c), zmap h' ≫ zmap h = zmap (h.trans h'))
    (σ : ∀ n : ℕ, U.obj (ofSimplex.obj ⦋n⦌) →
      ((mapHo (value p Set.univ (Δ.obj ⦋n⦌ₛ))).obj (HomotopyCategory.mk (v.app _ x)) ⟶
        (mapHo (value p Set.univ (Δ.obj ⦋n⦌ₛ))).obj (HomotopyCategory.mk (v.app _ x))))
    (κ : ∀ a (n : ℕ), (eval U (ofSimplex.obj ⦋n⦌)).obj (V.obj a) →+
      ((mapHo (value p Set.univ (Δ.obj ⦋n⦌ₛ))).obj (HomotopyCategory.mk (v.app _ (z a))) ⟶
        (mapHo (value p Set.univ (Δ.obj ⦋n⦌ₛ))).obj (HomotopyCategory.mk (v.app _ x))))
    (hκσ : ∀ a n (r : U.obj (ofSimplex.obj ⦋n⦌)) t, κ a n (r • t) = κ a n t ≫ σ n r)
    (hκT : ∀ {a b} (h : a ≤ b) n t,
      (mapHo (value p Set.univ (Δ.obj ⦋n⦌ₛ))).map ((mapHo v).map (zmap h)) ≫ κ a n t =
        κ b n ((eval U _).map (V.map (homOfLE h)) t))
    (hκθ : ∀ a n (i : Fin (n + 2)) t,
      (valueArrows p Set.univ).transportMap (isFibreModel_fibreι p)
          (fun θ => isStronglyCocartesian_valueArrows p Set.univ (hz a) θ)
          (Δ.map (SemiSimplexCategory.semiFace i)) _ (κ a n t) =
        κ a (n + 1) (transition (V.obj a) (ofSimplex.map (SimplexCategory.δ i)) t))
    (φ : ∀ a (n : ℕ), ((eval U (ofSimplex.obj ⦋n⦌)).obj (V.obj a) →ₗ[U.obj (ofSimplex.obj ⦋n⦌)]
        U.obj (ofSimplex.obj ⦋n⦌)) →
      ((mapHo (value p Set.univ (Δ.obj ⦋n⦌ₛ))).obj (HomotopyCategory.mk (v.app _ x)) ⟶
        (mapHo (value p Set.univ (Δ.obj ⦋n⦌ₛ))).obj (HomotopyCategory.mk (v.app _ (z a)))))
    (hφ : ∀ a n f t, φ a n f ≫ κ a n t = σ n (f t))
    (hφsum : ∀ {a b} (h : a ≤ b) (n k : ℕ)
      (f : Fin k → ((eval U (ofSimplex.obj ⦋n⦌)).obj (V.obj a) →ₗ[U.obj (ofSimplex.obj ⦋n⦌)]
        U.obj (ofSimplex.obj ⦋n⦌)))
      (g : Fin k → (eval U (ofSimplex.obj ⦋n⦌)).obj (V.obj b)),
      (∀ t, (eval U _).map (V.map (homOfLE h)) t = ∑ l, f l t • g l) →
        (mapHo (value p Set.univ (Δ.obj ⦋n⦌ₛ))).map ((mapHo v).map (zmap h)) =
          ∑ l, κ b n (g l) ≫ φ a n (f l))
    (hMz : ∀ a (y : C _⦋0⦌), ∃ M : NerveModule U, IsCartesian M ∧
      ∃ e : ∀ n : ℕ, ((NerveModule.underlying U).obj M).obj (ofSimplex.obj ⦋n⦌) ≃+
          ((mapHo (value p Set.univ (Δ.obj ⦋n⦌ₛ))).obj (HomotopyCategory.mk (v.app _ (z a))) ⟶
            (mapHo (value p Set.univ (Δ.obj ⦋n⦌ₛ))).obj (HomotopyCategory.mk (v.app _ y))),
        ∀ (n : ℕ) (i : Fin (n + 2)) t,
          e (n + 1) (((NerveModule.underlying U).obj M).map
              (ofSimplex.map (SimplexCategory.δ i)) t) =
            (valueArrows p Set.univ).transportMap (isFibreModel_fibreι p)
              (fun θ => isStronglyCocartesian_valueArrows p Set.univ (hz a) θ)
              (Δ.map (SemiSimplexCategory.semiFace i)) _ (e n t))
    (hMx : ∀ y : C _⦋0⦌, ∃ M : NerveModule U, IsCartesian M ∧
      ∃ e : ∀ n : ℕ, (eval U (ofSimplex.obj ⦋n⦌)).obj M ≃+
          ((mapHo (value p Set.univ (Δ.obj ⦋n⦌ₛ))).obj (HomotopyCategory.mk (v.app _ x)) ⟶
            (mapHo (value p Set.univ (Δ.obj ⦋n⦌ₛ))).obj (HomotopyCategory.mk (v.app _ y))),
        (∀ n r t, e n (r • t) = σ n r ≫ e n t) ∧
        ∀ (n : ℕ) (i : Fin (n + 2)) t,
          e (n + 1) (transition M (ofSimplex.map (SimplexCategory.δ i)) t) =
            (valueArrows p Set.univ).transportMap (isFibreModel_fibreι p)
              (fun θ => isStronglyCocartesian_valueArrows p Set.univ hx θ)
              (Δ.map (SemiSimplexCategory.semiFace i)) _ (e n t))
    (F : C _⦋0⦌)
    (hzero : letI := suspensionHasShift hC
      ∀ a (i : ℤ), Subsingleton (hoObj (z a) ⟶ (hoObj F)⟦i⟧))
    (i : ℤ) (y : C _⦋0⦌)
    (hy : letI := suspensionHasShift hC; hoObj y = (hoObj F)⟦i⟧) :
    Subsingleton ((mapHo (value p Set.univ (Δ.obj ⦋0⦌ₛ))).obj (HomotopyCategory.mk (v.app _ x)) ⟶
      (mapHo (value p Set.univ (Δ.obj ⦋0⦌ₛ))).obj (HomotopyCategory.mk (v.app _ y))) := by
  classical
  -- the sections
  let W : SSet.{u} := (sectionsIn p Set.univ : SSet.{u})
  have hW : IsStableCategory W := isStableCategory_sectionsIn hp hfib hF hst
  have : Quasicategory W := hW.quasicategory
  have := fun b : B => quasicategory_fibre p (nerveEquiv.symm b)
  let := suspensionHasShift hW
  let φW := suspensionShiftIso hW
  let : Preadditive (hoFunctor.obj W) := hoPreadditive hW
  let : Preadditive ((truncation 2).obj W).HomotopyCategory :=
    inferInstanceAs (Preadditive (hoFunctor.obj W))
  have := hasZeroObject_hoFunctor hW.exists_zero
  have := additive_shiftFunctor_hoFunctor hW
  let := cofiberPretriangulated hW φW
  have := isTriangulated_of_isCofiberTriangle hW (φ := φW) fun _ => Iff.rfl
  -- the fibres
  let E : ℕ → SSet.{u} := fun n => (fibre p (nerveEquiv.symm (Δ.obj ⦋n⦌ₛ)) : SSet.{u})
  have hE : ∀ n, IsStableCategory (E n) := fun n => hst _
  have : ∀ n, Quasicategory (E n) := fun n => (hE n).quasicategory
  let (n : ℕ) := suspensionHasShift (hE n)
  let φE := fun n => suspensionShiftIso (hE n)
  let (n : ℕ) : Preadditive (hoFunctor.obj (E n)) :=
    ‹∀ b, Preadditive ((truncation 2).obj
      (fibre p (nerveEquiv.symm b) : SSet.{u})).HomotopyCategory› (Δ.obj ⦋n⦌ₛ)
  have := fun n => hasZeroObject_hoFunctor (hE n).exists_zero
  have := fun n => additive_shiftFunctor_hoFunctor (hE n)
  let (n : ℕ) := cofiberPretriangulated (hE n) (φE n)
  -- `C`
  let := suspensionHasShift hC
  let φC := suspensionShiftIso hC
  let : Preadditive (hoFunctor.obj C) := hoPreadditive hC
  have := hasZeroObject_hoFunctor hC.exists_zero
  have := additive_shiftFunctor_hoFunctor hC
  let := cofiberPretriangulated hC φC
  -- exactness
  have hcW := isCocomplete_sectionsIn hp hfib hF
  have hval := fun b => preservesSmallColimits_value hp hfib hF b
  have htG : ∀ n, ∃ h : (hoFunctor.map (value p Set.univ (Δ.obj ⦋n⦌ₛ))).toFunctor.CommShift ℤ,
      @Functor.IsTriangulated _ _ _ _ _ _
        (hoFunctor.map (value p Set.univ (Δ.obj ⦋n⦌ₛ))).toFunctor h _ _ _ _ _ _ _ _ := fun n =>
    exists_isTriangulated_of_preservesSmallColimits (hval _) (hE n).exists_zero φW (φE n)
      hW.exists_zero (hasColimitsOfShape_of_isCocomplete hcW fun _ => inferInstance)
      (fun _ => Iff.rfl) fun _ => Iff.rfl
  choose hGs hGt using htG
  let G : ∀ n : ℕ, hoFunctor.obj W ⥤ hoFunctor.obj (E n) :=
    fun n => mapHo (value p Set.univ (Δ.obj ⦋n⦌ₛ))
  let (n : ℕ) : (G n).CommShift ℤ := hGs n
  have (n : ℕ) : (G n).IsTriangulated := hGt n
  have hadd : ∀ b, (mapHo (value p Set.univ b)).Additive := fun b => by
    obtain ⟨n, rfl⟩ := hΔ b
    exact (inferInstance : (G n).Additive)
  obtain ⟨hΦs, hΦt⟩ := exists_isTriangulated_of_preservesSmallColimits
    (preservesSmallColimits_of_values hp hfib hF v hvc) hW.exists_zero φC φW hC.exists_zero hcC
    (fun _ => Iff.rfl) (fun _ => Iff.rfl)
  let Φ : hoFunctor.obj C ⥤ hoFunctor.obj W := mapHo v
  let : Φ.CommShift ℤ := hΦs
  have : Φ.IsTriangulated := hΦt
  have : Φ.Additive := inferInstance
  have : Φ.Full := full_mapHomotopyCategory_of_isFullyFaithful hv
  have : Φ.Faithful := faithful_mapHomotopyCategory_of_isFullyFaithful hv
  -- countable sums
  obtain ⟨hcop, hcopG⟩ := hasCoproducts_sectionsIn hp hfib hF
  let eN : Discrete (ULift.{w} ℕ) ≌ Discrete ℕ := Discrete.equivalence Equiv.ulift
  have : Limits.HasColimitsOfShape (Discrete ℕ) (hoFunctor.obj W) :=
    @Limits.hasColimitsOfShape_of_equivalence _ _ _ _ _ _ eN (hcop (ULift.{w} ℕ))
  have (n : ℕ) : Limits.PreservesColimitsOfShape (Discrete ℕ) (G n) := by
    have := hcopG (Δ.obj ⦋n⦌ₛ) (ULift.{w} ℕ)
    have : Limits.PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) (G n) := this
    exact Limits.preservesColimitsOfShape_of_equiv eN (G n)
  -- the transports and free objects
  have hpc : ∀ b, SSet.HasFiniteColimits (fibre p (nerveEquiv.symm b) : SSet.{u}) := fun b =>
    hasFiniteColimits_of_stable (hst _)
  have hrex : ∀ {d e : B} (θ : d ⟶ e)
      {T : (fibre p (nerveEquiv.symm d) : SSet.{u}) ⟶ fibre p (nerveEquiv.symm e)},
      IsAssociatedFunctor p (nerve.edgeMk θ) T → SSet.IsRightExact T := fun {d e} θ {T} hT => by
    have := fun b : B => quasicategory_fibre p (nerveEquiv.symm b)
    exact (isRightExact_iff_isColimitCocone T).2 fun L _ h y hh =>
      preservesColimitsOfShape_associatedFunctor hp hF _ T hT L
        (fun _ => Countable.toSmall _) h y hh
  let T := valueArrows p Set.univ
  let hκ := isFibreModel_fibreι p
  obtain ⟨L', η', hη', -⟩ := exists_simplexTransport_isFree Δ hfin hp hpc hrex hx
  let A' : Pretriangulated.SimplexTransport G (Φ.obj (hoObj x)) :=
    T.simplexTransport hκ (fun θ => isStronglyCocartesian_valueArrows p Set.univ hx θ) Δ hη'
  have hfree := fun a => exists_simplexTransport_isFree Δ hfin hp hpc hrex (hz a)
  choose L η hη hLfree using hfree
  let zS : ιᵒᵖ ⥤ hoFunctor.obj W :=
    { obj := fun a => Φ.obj (hoObj (z a.unop))
      map := fun h => Φ.map (zmap h.unop.le)
      map_id := fun a => (congrArg Φ.map (hzid a.unop)).trans (Φ.map_id _)
      map_comp := fun h h' =>
        (congrArg Φ.map (hzcomp h'.unop.le h.unop.le).symm).trans (Φ.map_comp _ _) }
  let A : ∀ a, Pretriangulated.SimplexTransport G (zS.obj (op a)) := fun a =>
    T.simplexTransport hκ (fun θ => isStronglyCocartesian_valueArrows p Set.univ (hz a) θ) Δ (hη a)
  have hδ : ∀ {n : ℕ} (l : Fin (n + 2)), Δ.map (SectionArrows.semiHom (SimplexCategory.δ l)) =
      Δ.map (SemiSimplexCategory.semiFace l) := fun l =>
    congrArg Δ.map (SectionArrows.semiHom_δ l)
  have hact : ∀ a n (l : Fin (n + 2)) (M : hoFunctor.obj W)
      (f : (G n).obj (zS.obj (op a)) ⟶ (G n).obj (Φ.obj (hoObj x)))
      (g : (G n).obj (Φ.obj (hoObj x)) ⟶ (G n).obj M),
      (A a).act (SimplexCategory.δ l) M (f ≫ g) =
        (A a).act (SimplexCategory.δ l) _ f ≫ A'.act (SimplexCategory.δ l) M g :=
    fun a n l M f g => T.transportMap_composite hκ
      (fun θ => isStronglyCocartesian_valueArrows p Set.univ (hz a) θ)
      (fun θ => isStronglyCocartesian_valueArrows p Set.univ hx θ) _ M f g
  have hA : ∀ {a b : ι} (h : a ≤ b) (n : ℕ) (l : Fin (n + 2)) (M : hoFunctor.obj W)
      (f : (G n).obj (zS.obj (op a)) ⟶ (G n).obj M),
      (A b).act (SimplexCategory.δ l) M ((G n).map (zS.map (homOfLE h).op) ≫ f) =
        (G (n + 1)).map (zS.map (homOfLE h).op) ≫ (A a).act (SimplexCategory.δ l) M f := by
    intro a b h n l M f
    refine (T.transportMap_composite hκ
      (fun θ => isStronglyCocartesian_valueArrows p Set.univ (hz b) θ)
      (fun θ => isStronglyCocartesian_valueArrows p Set.univ (hz a) θ) _ M _ f).trans ?_
    refine congrArg (fun m => m ≫ (A a).act (SimplexCategory.δ l) M f) ?_
    refine ((congrArg (T.transportMap hκ _ _ _) (Category.id_comp _).symm).trans
      (T.transportMap_comp_map hκ _ _ (zS.map (homOfLE h).op) (𝟙 _))).trans ?_
    exact (congrArg (fun u => u ≫ _) (T.transportMap_self hκ _ _)).trans (Category.id_comp _)
  -- the translates
  let F' : hoFunctor.obj W := Φ.obj (hoObj F)
  have htr : ∀ j : ℤ, ∃ w : C _⦋0⦌,
      hoObj w = (shiftFunctor (hoFunctor.obj C) j).obj (hoObj F) := fun j =>
    Truncated.HomotopyCategory.mk_surjective (V := (truncation 2).obj C)
      ((shiftFunctor (hoFunctor.obj C) j).obj (hoObj F))
  choose w hw using htr
  let e : ∀ j : ℤ, Φ.obj (hoObj (w j)) ≅ F'⟦j⟧ := fun j =>
    Φ.mapIso (eqToIso (hw j)) ≪≫ (Φ.commShiftIso j).app (hoObj F)
  let post : ∀ (j : ℤ) (n : ℕ) (a : hoFunctor.obj W),
      ((G n).obj a ⟶ (G n).obj (Φ.obj (hoObj (w j)))) ≃+ ((G n).obj a ⟶ (G n).obj (F'⟦j⟧)) :=
    fun j n a => AddEquiv.ofBijective
      (AddMonoidHom.mk' (fun f => f ≫ (G n).map (e j).hom) fun f g => Preadditive.add_comp _ _ _ f g _)
      ⟨fun f g h => (cancel_mono ((G n).map (e j).hom)).1 h,
        fun f => ⟨f ≫ (G n).map (e j).inv, by simp [← Functor.map_comp]⟩⟩
  have hpost : ∀ (j : ℤ) {a : hoFunctor.obj W} (A₀ : Pretriangulated.SimplexTransport G a) (n : ℕ)
      (l : Fin (n + 2)) f, post j (n + 1) a (A₀.act (SimplexCategory.δ l) _ f) =
        A₀.act (SimplexCategory.δ l) _ (post j n a f) := fun j a A₀ n l f =>
    (A₀.act_natural _ (e j).hom f).symm
  -- the modules
  choose M hMc eM hMσ hMθ using fun j => hMx (w j)
  let m : ∀ j (n : ℕ), (eval U (ofSimplex.obj ⦋n⦌)).obj (M j) ≃+
      ((G n).obj (Φ.obj (hoObj x)) ⟶ (G n).obj (F'⟦j⟧)) := fun j n =>
    (eM j n).trans (post j n _)
  have hmθ : ∀ j (n : ℕ) (l : Fin (n + 2)) t,
      A'.act (SimplexCategory.δ l) (F'⟦j⟧) (m j n t) =
        m j (n + 1) (transition (M j) (ofSimplex.map (SimplexCategory.δ l)) t) := by
    intro j n l t
    refine (hpost j A' n l (eM j n t)).symm.trans (congrArg (post j (n + 1) _) ?_)
    refine Eq.trans ?_ (hMθ j n l t).symm
    exact congrArg (fun θ => T.transportMap hκ
      (fun θ => isStronglyCocartesian_valueArrows p Set.univ hx θ) θ _ (eM j n t)) (hδ l)
  obtain ⟨α, -, hαT, hαθ, hlater⟩ := DerivedGeometry.SupportConditions.exists_twistPairing V zS
    (fun j => F'⟦j⟧) M A A' (fun a j n l f g => hact a n l _ f g) σ κ hκσ
    (fun {a b} h n t => hκT h n t)
    (fun a n l t => (congrArg (fun θ => T.transportMap hκ
      (fun θ => isStronglyCocartesian_valueArrows p Set.univ (hz a) θ) θ _ (κ a n t)) (hδ l)).trans
        (hκθ a n l t))
    m (fun j n r t => (congrArg (post j n _) (hMσ j n r t)).trans
      (Category.assoc (σ n r) (eM j n t) ((G n).map (e j).hom)))
    hmθ fun a n => by
      let s₀ : ofSimplex.obj ⦋n⦌ := (0 : Fin (n + 1))
      obtain ⟨b, h, k, f, g, hfg⟩ := DerivedGeometry.SupportConditions.exists_sum_transition V π hπ
        hπt hinj (ofSimplex.obj ⦋n⦌) (NerveModule.flat_inlHom s₀ hU.nerve) (fun a => hV a _ s₀)
        (hunion _ s₀) a
      exact ⟨b, h, k, f, g, fun l => φ a n (f l), hfg, fun l t => hφ a n (f l) t,
        hφsum h n k f g hfg⟩
  have hG : ∀ {a a' : hoFunctor.obj W} (f : a ⟶ a'), (∀ n, IsIso ((G n).map f)) → IsIso f :=
    fun f hf => isIso_of_isIso_values (fun n : ℕ => Δ.obj ⦋n⦌ₛ) hΔ f hf
  have hzero' : ∀ a (g : zS.obj (op a) ⟶ F'⟦i⟧), g = 0 := by
    intro a g
    obtain ⟨g₀, hg₀⟩ := Φ.map_surjective (g ≫ (e i).inv)
    have : Subsingleton (hoObj (z a) ⟶ hoObj (w i)) := by
      rw [hw i]
      exact hzero a i
    refine (cancel_mono (e i).inv).1 (Eq.trans ?_ Limits.zero_comp.symm)
    rw [← hg₀, Subsingleton.elim g₀ 0, Functor.map_zero]
  have hsub := DerivedGeometry.SupportConditions.subsingleton_value_point_of_twists hG zS F' A hA
    (L := L) (η := η) (fun a => hLfree a) hU
    (fun a j => by
      obtain ⟨M', hM', e', he'⟩ := hMz a (w j)
      refine ⟨M', hM', fun n => (e' n).trans (post j n _), fun n l t => ?_⟩
      refine (congrArg (post j (n + 1) _) ?_).trans (hpost j (A a) n l (e' n t))
      refine (he' n l t).trans ?_
      exact congrArg (fun θ => T.transportMap hκ
        (fun θ => isStronglyCocartesian_valueArrows p Set.univ (hz a) θ) θ _ (e' n t)) (hδ l).symm)
    V π hπ hπθ hπt hinj hunion hMc α hαT hαθ hlater i hzero'
  -- back to the value
  let f₀ : ofSimplex.obj ⦋0⦌ ⟶ point := FintypeCat.homMk fun _ => PUnit.unit
  let g₀ : point ⟶ ofSimplex.obj ⦋0⦌ := FintypeCat.homMk fun _ => (0 : Fin 1)
  have hi₀ : f₀ ≫ g₀ = 𝟙 _ := FintypeCat.hom_ext _ _ fun a => Subsingleton.elim (α := Fin 1) _ _
  have hval₀ : Subsingleton ((eval U (ofSimplex.obj ⦋0⦌)).obj (M i)) := by
    let W₀ := (NerveModule.underlying U).obj (M i)
    refine ⟨fun a b => ?_⟩
    have key : ∀ c : W₀.obj (ofSimplex.obj ⦋0⦌), W₀.map g₀ (W₀.map f₀ c) = c := fun c => by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, hi₀, CategoryTheory.Functor.map_id]
      rfl
    exact (key a).symm.trans ((congrArg (W₀.map g₀) (hsub.elim _ _)).trans (key b))
  have hyw : hoObj y = hoObj (w i) := hy.trans (hw i).symm
  have hm : Subsingleton ((G 0).obj (Φ.obj (hoObj x)) ⟶ (G 0).obj (Φ.obj (hoObj (w i)))) :=
    (eM i 0).symm.toEquiv.subsingleton
  rw [← hyw] at hm
  exact hm

end InfinityCat.FreeSections
