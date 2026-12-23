import Canon.DerivedGeometry.ProjectiveModule
import Canon.Lemmas.DerivedGeometry.Cotangent.ModuleCofibres
import Canon.Lemmas.DerivedGeometry.FreeModule.Universal
import Canon.Lemmas.InfinityCat.EdgeSubcomplexHomotopy
import Canon.Lemmas.InfinityCat.Stable.Additive.Biproduct
import Canon.Lemmas.InfinityCat.Stable.CornerChange

/-!
# Cofibre sequences of sums

Two modules `M` and `N` over an animated algebra have a sum `P`, and the projection `P ⟶ N` is the
cofibre of `M ⟶ P`.  A map out of a free module is a tuple, so the free module of rank `m + n` is
the sum of those of ranks `m` and `n`.

## Main results

* `InfinityCat.exists_cofiber_of_sum`: the cofibre of a summand.
* `DerivedGeometry.Cotangent.exists_sum`: sums of modules.
* `DerivedGeometry.Cotangent.exists_sum_free`: sums of free modules.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet InfinityCat
open SSet.Truncated (mapHomotopyCategory)
open SSet.Truncated.HomotopyCategory (homMk homMk_id)
open InfinityCat.MapEdge (component)

noncomputable section

namespace InfinityCat

variable {C : SSet.{u}} [Quasicategory C]

/-- A pushout square stays one when an invertible map is attached to its last corner. -/
theorem exists_pushoutSquare_comp {z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (h : IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z))
    {x y P P' : C _⦋0⦌} {a : Edge x P} {b : Edge y P} {e : Edge P P'} {i : Edge x P'}
    (ha : z.app _ (unitSquareEdge 1 0 1 1).edge = a.edge)
    (hb : z.app _ (unitSquareEdge 0 1 1 1).edge = b.edge) (he : IsIso (homMk e.toTruncated))
    (hi : homMk a.toTruncated ≫ homMk e.toTruncated = homMk i.toTruncated) :
    ∃ (z' : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (j : Edge y P'),
      IsPushoutSquare ((unitSquareTriangle 0 1).map z') ((unitSquareTriangle 1 0).map z') ∧
      z'.app _ (unitSquareVertex 0 0) = z.app _ (unitSquareVertex 0 0) ∧
      z'.app _ (unitSquareEdge 1 0 1 1).edge = i.edge ∧
      z'.app _ (unitSquareEdge 0 1 1 1).edge = j.edge ∧
      homMk b.toTruncated ≫ homMk e.toTruncated = homMk j.toTruncated := by
  obtain ⟨r, htop, hright, hleft, hbot⟩ := exists_square_of_homMk_eq (Edge.id x) i a e
    ((congrArg (· ≫ _) (homMk_id _)).trans ((Category.id_comp _).trans hi.symm))
  obtain ⟨D, rfl, rfl⟩ := exists_rectangle z r (column_eq _ _ (ha.trans hleft.symm))
  obtain ⟨j, hj, hbe⟩ := exists_outerRow D 1 b e hb hbot
  refine ⟨stdSimplex.δ 1 ▷ Δ[1] ≫ D, j, isPushoutSquare_outer h
    (isPushoutSquare_of_invertible_horizontal _ fun l => ?_), ?_, ?_, hj, hbe⟩
  · obtain rfl | rfl : l = 0 ∨ l = 1 := (by decide : ∀ l : Fin 2, l = 0 ∨ l = 1) l
    · exact htop.symm ▸
        (isInvertibleEdge_iff_isIso_homMk (Edge.id x)).2 (homMk_id _ ▸ inferInstance)
    · exact hbot.symm ▸ (isInvertibleEdge_iff_isIso_homMk e).2 he
  · exact congrArg (D.app (op ⦋0⦌)) (Prod.ext (SSet.stdSimplex.ext _ _ fun _ => rfl) rfl)
  · refine (congrArg (D.app (op ⦋1⦌))
      (?_ : (stdSimplex.δ 1 ▷ Δ[1]).app _ (unitSquareEdge 1 0 1 1).edge =
        (stdSimplex.δ 0 ▷ Δ[1]).app _ (unitSquareEdge 1 0 1 1).edge)).trans hright
    exact Prod.ext (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl) rfl

/-- A map out of the sum `P` of `x` and `y` that is zero on `x` and invertible on `y` is the map to
the cofibre of `x ⟶ P`. -/
theorem exists_cofiber_of_isIso {z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (h : IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z))
    (h₀ : IsZeroVertex C (z.app _ (unitSquareVertex 0 0)))
    {x y P y' o : C _⦋0⦌} {i : Edge x P} {j : Edge y P} {w : Edge P y'} {f : Edge x o}
    {g : Edge o y'} (hi : z.app _ (unitSquareEdge 1 0 1 1).edge = i.edge)
    (hj : z.app _ (unitSquareEdge 0 1 1 1).edge = j.edge)
    (hjw : IsIso (homMk j.toTruncated ≫ homMk w.toTruncated)) (ho : IsZeroVertex C o)
    (hw : homMk f.toTruncated ≫ homMk g.toTruncated =
      homMk i.toTruncated ≫ homMk w.toTruncated) : ∃ F : i.Cofiber, F.π.edge = w.edge := by
  obtain ⟨r, htop, -, hleft, hbot⟩ := exists_square_of_homMk_eq f g i w hw
  obtain ⟨D, rfl, rfl⟩ := exists_rectangle z r (column_eq _ _ (hi.trans hleft.symm))
  obtain ⟨c, hc, hjc⟩ := exists_outerRow D 1 j w hj hbot
  have ho' : IsPushoutSquare ((unitSquareTriangle 0 1).map (stdSimplex.δ 1 ▷ Δ[1] ≫ D))
      ((unitSquareTriangle 1 0).map (stdSimplex.δ 1 ▷ Δ[1] ≫ D)) :=
    isPushoutSquare_of_invertible_horizontal _ fun l => by
      obtain rfl | rfl : l = 0 ∨ l = 1 := (by decide : ∀ l : Fin 2, l = 0 ∨ l = 1) l
      · refine (isInvertibleEdge_iff_isIso_homMk
          ((unitSquareEdge 0 0 1 0).map (stdSimplex.δ 1 ▷ Δ[1] ≫ D))).2
          ((isZero_hoObj (?_ : IsZeroVertex C _)).isIso (isZero_hoObj (?_ : IsZeroVertex C _)) _)
        · exact cast (congrArg (IsZeroVertex C) (congrArg (D.app (op ⦋0⦌))
            (Prod.ext (SSet.stdSimplex.ext _ _ fun _ => rfl) rfl))) h₀
        · refine cast (congrArg (IsZeroVertex C) ?_) ho
          refine (f.tgt_eq.symm.trans ((congrArg (C.δ 0) htop.symm).trans
            ((unitSquareEdge 0 0 1 0).map (stdSimplex.δ 0 ▷ Δ[1] ≫ D)).tgt_eq)).trans ?_
          exact congrArg (D.app (op ⦋0⦌)) (Prod.ext (SSet.stdSimplex.ext _ _ fun _ => rfl) rfl)
      · exact hc.symm ▸ (isInvertibleEdge_iff_isIso_homMk c).2 (hjc ▸ hjw)
  obtain ⟨g', d, σ₁, σ₂, hσ⟩ := exists_isPushoutSquare_of_sides
    ((isPushoutSquare_transposition_iff _).2 (isPushoutSquare_right h ho')) (p := i) (f := f)
    (q := w) hleft htop hbot
  exact ⟨⟨y', o, w, f, g', d, σ₁, σ₂, ⟨ho, hσ⟩⟩, rfl⟩

/-- **The cofibre of a summand**: if `i` and `j` make `P` the sum of `x` and `y` in the homotopy
category, the projection to `y` is the map to the cofibre of `i`. -/
theorem exists_cofiber_of_sum {z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (h : IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z))
    (h₀ : IsZeroVertex C (z.app _ (unitSquareVertex 0 0))) {x y Z P : C _⦋0⦌} {a : Edge x Z}
    {b : Edge y Z} (ha : z.app _ (unitSquareEdge 1 0 1 1).edge = a.edge)
    (hb : z.app _ (unitSquareEdge 0 1 1 1).edge = b.edge) {i : Edge x P} {j : Edge y P}
    (hij : ∀ (t : C _⦋0⦌) (f : hoObj x ⟶ hoObj t) (g : hoObj y ⟶ hoObj t),
      ∃! l : hoObj P ⟶ hoObj t, homMk i.toTruncated ≫ l = f ∧ homMk j.toTruncated ≫ l = g) :
    ∃ (w : Edge P y) (F : i.Cofiber), F.π.edge = w.edge ∧
      homMk j.toTruncated ≫ homMk w.toTruncated = 𝟙 _ := by
  -- the corner of the square is `P`
  obtain ⟨φ, ⟨hφa, hφb⟩, -⟩ :=
    existsUnique_desc z h₀ h a b ha hb (homMk i.toTruncated) (homMk j.toTruncated)
  obtain ⟨ψ, ⟨hψi, hψj⟩, -⟩ := hij Z (homMk a.toTruncated) (homMk b.toTruncated)
  have hφψ : φ ≫ ψ = 𝟙 _ := (existsUnique_desc z h₀ h a b ha hb _ _).unique
    ⟨(Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ψ) hφa).trans hψi),
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ψ) hφb).trans hψj)⟩
    ⟨Category.comp_id _, Category.comp_id _⟩
  have hψφ : ψ ≫ φ = 𝟙 _ := (hij _ _ _).unique
    ⟨(Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ) hψi).trans hφa),
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ φ) hψj).trans hφb)⟩
    ⟨Category.comp_id _, Category.comp_id _⟩
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq φ
  obtain ⟨z', j', hz', h₀₀, hi', hj', hbe⟩ :=
    exists_pushoutSquare_comp h ha hb ⟨ψ, hφψ, hψφ⟩ hφa
  -- the projection
  obtain ⟨f⟩ := ((isStronglyFinal_iff_isHomTerminal _).2 h₀.2).nonempty_edge x
  obtain ⟨g⟩ := (isStronglyInitial_of_isHomInitial h₀.1).nonempty_edge y
  obtain ⟨w, ⟨hiw, hjw⟩, -⟩ := hij y (homMk f.toTruncated ≫ homMk g.toTruncated) (𝟙 _)
  obtain ⟨w, rfl⟩ := TwoCells.exists_homMk_eq w
  have hjw' := (congrArg (· ≫ homMk w.toTruncated) (hbe.symm.trans hφb)).trans hjw
  obtain ⟨F, hF⟩ := exists_cofiber_of_isIso hz' (h₀₀ ▸ h₀) hi' hj'
    (hjw'.symm ▸ IsIso.id (hoObj y)) h₀ hiw.symm
  exact ⟨w, F, hF, hjw⟩

/-- If the points of the values of `G` are the pairs of points of those of `G₁` and `G₂`, an object
with a universal point of `G` is the sum of objects with universal points of `G₁` and `G₂`. -/
theorem exists_sum_of_isUniversalArrow {S : SSet.{u}} [Quasicategory S] {G G₁ G₂ : C ⟶ S}
    {H₁ H₂ : C ⊗ Δ[1] ⟶ S} {h₁ : ι₀ ≫ H₁ = G} {h₁' : ι₁ ≫ H₁ = G₁} {h₂ : ι₀ ≫ H₂ = G}
    {h₂' : ι₁ ≫ H₂ = G₂} {t : S _⦋0⦌}
    (hG : ∀ X, Function.Bijective fun v : hoObj t ⟶ hoObj (G.app _ X) =>
      ((v ≫ homMk (component H₁ h₁ h₁' X).toTruncated : hoObj t ⟶ hoObj (G₁.app _ X)),
        (v ≫ homMk (component H₂ h₂ h₂' X).toTruncated : hoObj t ⟶ hoObj (G₂.app _ X))))
    {d d₁ d₂ : C _⦋0⦌} {e : Edge t (G.app _ d)} {e₁ : Edge t (G₁.app _ d₁)}
    {e₂ : Edge t (G₂.app _ d₂)} (he : IsUniversalArrow G e) (he₁ : IsUniversalArrow G₁ e₁)
    (he₂ : IsUniversalArrow G₂ e₂) :
    ∃ (i : Edge d₁ d) (j : Edge d₂ d), ∀ (X : C _⦋0⦌) (f : hoObj d₁ ⟶ hoObj X)
      (g : hoObj d₂ ⟶ hoObj X), ∃! m : hoObj d ⟶ hoObj X,
        homMk i.toTruncated ≫ m = f ∧ homMk j.toTruncated ≫ m = g := by
  have key : ∀ {G' : C ⟶ S} {H : C ⊗ Δ[1] ⟶ S} (h : ι₀ ≫ H = G) (h' : ι₁ ≫ H = G')
      {d' : C _⦋0⦌} {e' : Edge t (G'.app _ d')} (_ : IsUniversalArrow G' e'), ∃ i : Edge d' d,
        ∀ (X : C _⦋0⦌) (m : hoObj d ⟶ hoObj X) (f : hoObj d' ⟶ hoObj X),
          homMk i.toTruncated ≫ m = f ↔ (homMk e.toTruncated ≫
            (mapHomotopyCategory ((truncation 2).map G)).map m) ≫
              homMk (component H h h' X).toTruncated =
            homMk e'.toTruncated ≫ (mapHomotopyCategory ((truncation 2).map G')).map f := by
    intro G' H h h' d' e' he'
    obtain ⟨i, hi⟩ := (he'.bijective_homMk d).2
      (homMk e.toTruncated ≫ homMk (component H h h' d).toTruncated)
    obtain ⟨i, rfl⟩ := TwoCells.exists_homMk_eq i
    refine ⟨i, fun X m f => (he'.bijective_homMk X).1.eq_iff.symm.trans (Eq.congr_left ?_)⟩
    obtain ⟨m, rfl⟩ := TwoCells.exists_homMk_eq m
    refine (congrArg (_ ≫ ·) (Functor.map_comp _ _ _)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hi).trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans
        (Category.assoc _ _ _).symm))))
    exact (MapEdge.edgeClass_component_natural H h h' m).symm
  obtain ⟨i, hi⟩ := key h₁ h₁' he₁
  obtain ⟨j, hj⟩ := key h₂ h₂' he₂
  refine ⟨i, j, fun X f g => ?_⟩
  obtain ⟨m, hm, hu⟩ := ((hG X).comp (he.bijective_homMk X)).existsUnique
    (homMk e₁.toTruncated ≫ (mapHomotopyCategory ((truncation 2).map G₁)).map f,
      homMk e₂.toTruncated ≫ (mapHomotopyCategory ((truncation 2).map G₂)).map g)
  exact ⟨m, ⟨(hi X m f).2 (congrArg Prod.fst hm), (hj X m g).2 (congrArg Prod.snd hm)⟩,
    fun m' h => hu m' (Prod.ext ((hi X m' f).1 h.1) ((hj X m' g).1 h.2))⟩

omit [Quasicategory C] in
/-- Whether two edges form a product in the homotopy category does not depend on the names of their
ends. -/
theorem bijective_pair_congr {t x y z x' y' z' : C _⦋0⦌} {a : Edge x y} {b : Edge x z}
    {a' : Edge x' y'} {b' : Edge x' z'} (ha : a.edge = a'.edge) (hb : b.edge = b'.edge)
    (h : Function.Bijective fun v : hoObj t ⟶ hoObj x =>
      ((v ≫ homMk a.toTruncated : hoObj t ⟶ hoObj y),
        (v ≫ homMk b.toTruncated : hoObj t ⟶ hoObj z))) :
    Function.Bijective fun v : hoObj t ⟶ hoObj x' =>
      ((v ≫ homMk a'.toTruncated : hoObj t ⟶ hoObj y'),
        (v ≫ homMk b'.toTruncated : hoObj t ⟶ hoObj z')) := by
  obtain rfl : x = x' := a.src_eq.symm.trans ((congrArg (C.δ 1) ha).trans a'.src_eq)
  obtain rfl : y = y' := a.tgt_eq.symm.trans ((congrArg (C.δ 0) ha).trans a'.tgt_eq)
  obtain rfl : z = z' := b.tgt_eq.symm.trans ((congrArg (C.δ 0) hb).trans b'.tgt_eq)
  obtain rfl := Edge.ext ha
  obtain rfl := Edge.ext hb
  exact h

end InfinityCat

namespace DerivedGeometry.Cotangent

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

open PolynomialModuleCat
open animatedModules (freeOver)

variable {k : Type u} [CommRing k]

/-- Two modules over an animated algebra have a sum. -/
theorem exists_sum {B : (animatedAlgebras k) _⦋0⦌} (M N : (modulesOver B : SSet.{u + 1}) _⦋0⦌) :
    ∃ (z : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (modulesOver B : SSet.{u + 1}))
      (P : (modulesOver B : SSet.{u + 1}) _⦋0⦌) (a : Edge M P) (b : Edge N P),
      IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) ∧
      IsZeroVertex _ (z.app _ (unitSquareVertex 0 0)) ∧
      z.app _ (unitSquareEdge 1 0 1 1).edge = a.edge ∧
      z.app _ (unitSquareEdge 0 1 1 1).edge = b.edge := by
  have := quasicategory_animatedAlgebras k
  have := innerFibration_toAlgebra (k := k)
  have := quasicategory_modulesOver B
  have h₀ := isZeroVertex_zeroObject B
  have hf := (isStronglyFinal_iff_isHomTerminal _).2 h₀.2
  obtain ⟨e⟩ := (isStronglyInitial_zeroObject B).nonempty_edge M
  obtain ⟨e'⟩ := (isStronglyInitial_zeroObject B).nonempty_edge N
  obtain ⟨f⟩ := hf.nonempty_edge M
  obtain ⟨f'⟩ := hf.nonempty_edge N
  obtain ⟨w, he, -, he', -⟩ :=
    exists_square_of_homMk_eq e f e' f' ((isZero_hoObj h₀).eq_of_src _ _)
  have hB := isInitialExtension_const_span B
  obtain ⟨y, hy, hs, hp⟩ := exists_pushoutSquare_over_algebras
    (squareSpan.ι ≫ w ≫ (fibre (animatedModules.toAlgebra k) B).ι) hB
    (by rw [Category.assoc, Category.assoc, fibre_ι_comp, SSet.comp_const, SSet.comp_const])
  let z : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (modulesOver B : SSet.{u + 1}) :=
    Subcomplex.lift y (range_le_fibre _ _ _ hp)
  have hz : squareSpan.ι ≫ z = squareSpan.ι ≫ w := by
    rw [← cancel_mono (fibre (animatedModules.toAlgebra k) B).ι, Category.assoc,
      Subcomplex.lift_ι, hs, Category.assoc]
  have h10 : z.app _ (unitSquareEdge 0 0 1 0).edge = e.edge :=
    (congrArg (fun φ : (squareSpan : SSet.{u + 1}) ⟶ _ => φ.app (op ⦋1⦌)
      ⟨(unitSquareEdge 0 0 1 0).edge, Or.inr fun l => by fin_cases l <;> rfl⟩) hz).trans he
  have h01 : z.app _ (unitSquareEdge 0 0 0 1).edge = e'.edge :=
    (congrArg (fun φ : (squareSpan : SSet.{u + 1}) ⟶ _ => φ.app (op ⦋1⦌)
      ⟨(unitSquareEdge 0 0 0 1).edge, Or.inl fun l => by fin_cases l <;> rfl⟩) hz).trans he'
  refine ⟨z, z.app _ (unitSquareVertex 1 1), ((unitSquareEdge 1 0 1 1).map z).ofEq ?_ rfl,
    ((unitSquareEdge 0 1 1 1).map z).ofEq ?_ rfl,
    isPushoutSquare_fibre z ((Subcomplex.lift_ι _ _).symm ▸ hy) hB, ?_, rfl, rfl⟩
  · exact ((unitSquareEdge 0 0 1 0).map z).tgt_eq.symm.trans
      ((congrArg ((modulesOver B : SSet.{u + 1}).δ 0) h10).trans e.tgt_eq)
  · exact ((unitSquareEdge 0 0 0 1).map z).tgt_eq.symm.trans
      ((congrArg ((modulesOver B : SSet.{u + 1}).δ 0) h01).trans e'.tgt_eq)
  · rw [show z.app (op ⦋0⦌) (unitSquareVertex 0 0) = zeroObject B from
      ((unitSquareEdge 0 0 1 0).map z).src_eq.symm.trans
        ((congrArg ((modulesOver B : SSet.{u + 1}).δ 1) h10).trans e.src_eq)]
    exact h₀

/-- The free module of rank `m + n` is the sum of those of ranks `m` and `n`. -/
theorem exists_sum_free (B : (animatedAlgebras k) _⦋0⦌) (m n : ℕ) :
    ∃ (i : Edge (freeOver m B) (freeOver (m + n) B))
      (j : Edge (freeOver n B) (freeOver (m + n) B)), ∀ (X : (modulesOver B) _⦋0⦌)
      (f : hoObj (freeOver m B) ⟶ hoObj X) (g : hoObj (freeOver n B) ⟶ hoObj X),
        ∃! l : hoObj (freeOver (m + n) B) ⟶ hoObj X,
          homMk i.toTruncated ≫ l = f ∧ homMk j.toTruncated ≫ l = g := by
  have := quasicategory_modulesOver B
  have ht := (isStronglyFinal_iff_isHomTerminal SSet.kanComplexNerve.point.{u}).2
    SSet.isHomTerminal_pt.{u}
  obtain ⟨e, he⟩ := exists_isUniversalArrow_free (m + n) B ht (freeOver (m + n) B).2
  obtain ⟨e₁, he₁⟩ := exists_isUniversalArrow_free m B ht (freeOver m B).2
  obtain ⟨e₂, he₂⟩ := exists_isUniversalArrow_free n B ht (freeOver n B).2
  let q : (modulesOver B : SSet.{u + 1}) ⟶
      (ihom (opIndex (PolynomialModuleCat k))).obj SSet.infinityCategoryOfSpaces.{u} :=
    (fibre (animatedModules.toAlgebra k) B).ι ≫ animatedModules.ι k
  have h₀ {P Q : PolynomialModuleCat k} (f : P ⟶ Q) :
      ι₀ ≫ q ▷ Δ[1] ≫ evalAtEdge SSet.infinityCategoryOfSpaces.{u} (opEdgeAt f) =
        q ≫ SSet.evalAt _ (opVertex Q) :=
    (ι₀_comp_assoc _ _).trans (congrArg (q ≫ ·) (ι₀_evalAtEdge _ _))
  have h₁ {P Q : PolynomialModuleCat k} (f : P ⟶ Q) :
      ι₁ ≫ q ▷ Δ[1] ≫ evalAtEdge SSet.infinityCategoryOfSpaces.{u} (opEdgeAt f) =
        q ≫ SSet.evalAt _ (opVertex P) :=
    (ι₁_comp_assoc _ _).trans (congrArg (q ≫ ·) (ι₁_evalAtEdge _ _))
  have hc (X : (modulesOver B : SSet.{u + 1}) _⦋0⦌) {P Q : PolynomialModuleCat k} (f : P ⟶ Q) :
      (SpacesProduct.edgeOfHom (ObjectProperty.homMk (spaceMap (SSet.homOfVertex X.1.1) f) :
          kanObj _ (op Q) ⟶ kanObj _ (op P))).edge = (component _ (h₀ f) (h₁ f) X).edge := by
    refine (edge_map_opEdgeAt _ f).symm.trans
      ((component_evalAtEdge SSet.infinityCategoryOfSpaces.{u} (opEdgeAt f) X.1.1).symm.trans
        (congrArg SSet.yonedaEquiv ?_))
    rw [← Category.assoc, lift_whiskerRight, const_comp]
    rfl
  refine exists_sum_of_isUniversalArrow (h₁ := h₀ (inl (basisPair k m) (basisPair k n)))
    (h₁' := h₁ _) (h₂ := h₀ (inr (basisPair k m) (basisPair k n))) (h₂' := h₁ _)
    (fun X => ?_) he he₁ he₂
  obtain ⟨W, hW⟩ := SpacesProduct.exists_vertexOf_eq SSet.kanComplexNerve.point.{u}
  have hX := (isHomotopyProduct_iff_isHomotopyEquivalence _ _).2
    (((vertex_mem_fullSubcomplex_iff _).1 X.1.2).2 (basisPair k m) (basisPair k n)) W
  rw [hW] at hX
  exact bijective_pair_congr (hc X _) (hc X _) hX

/-- **Sums of modules**: two modules `M` and `N` over an animated algebra have a sum `P`, and `N` is
the cofibre of `M ⟶ P`. -/
theorem exists_cofiber_sum {B : (animatedAlgebras k) _⦋0⦌} (M N : (modulesOver B) _⦋0⦌) :
    ∃ (P : (modulesOver B) _⦋0⦌) (i : Edge M P) (j : Edge N P) (w : Edge P N) (F : i.Cofiber),
      F.π.edge = w.edge ∧ Nonempty (Edge.CompStruct j w (.id N)) := by
  have := quasicategory_modulesOver B
  obtain ⟨z, P, a, b, hz, h₀, ha, hb⟩ := exists_sum M N
  obtain ⟨w, F, hF, hw⟩ := exists_cofiber_of_sum hz h₀ ha hb
    fun t f g => existsUnique_desc z h₀ hz a b ha hb f g
  exact ⟨P, a, b, w, F, hF, (TwoCells.nonempty_compStruct_iff _ _ _).2 (hw.trans (homMk_id _).symm)⟩

/-- **Free modules**: the free module of rank `n` is the cofibre of a map from that of rank `m` to
that of rank `m + n`. -/
theorem exists_cofiber_free (B : (animatedAlgebras k) _⦋0⦌) (m n : ℕ) :
    ∃ (v : Edge (freeOver m B) (freeOver (m + n) B))
      (w : Edge (freeOver (m + n) B) (freeOver n B)) (F : v.Cofiber), F.π.edge = w.edge := by
  have := quasicategory_modulesOver B
  obtain ⟨i, j, hij⟩ := exists_sum_free B m n
  obtain ⟨z, P, a, b, hz, h₀, ha, hb⟩ := exists_sum (freeOver m B) (freeOver n B)
  obtain ⟨w, F, hF, -⟩ := exists_cofiber_of_sum hz h₀ ha hb hij
  exact ⟨i, w, F, hF⟩

end DerivedGeometry.Cotangent

end
