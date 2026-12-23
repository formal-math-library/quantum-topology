/-
The decorated spheres of defect data as bordisms without ends.
-/
import Canon.Lemmas.DefectTQFT.Bord.ManifoldData.Proofs.Comparison
import Canon.Lemmas.DefectTQFT.SmoothBord.Proofs.EquivalentIff
import Canon.Lemmas.FurtherNotions.DefectData.UnderlyingIso

/-!
# Decorated spheres as bordisms

The spheres that may surround a point of defect data of dimension at most four are the classes of
decorated bordisms with smooth strata from nothing to nothing whose underlying manifold is a sphere.
A class of complexes belongs to the class of bordisms that its complexes triangulate.

## Main results

* `DefectTQFT.isDefectSphere_raise_iff`: the spheres around points are those of the data for the
  strata of positive dimension.
* `DefectTQFT.existsUnique_equiv_sphereBordisms`: **the spheres as bordisms**.

## See more

* N. Carqueville, I. Runkel, G. Schaumann, *Orbifolds of n-dimensional defect TQFTs*, (2.16)
-/

open CategoryTheory MonoidalCategory OrientedStratified

universe u v

namespace DefectTQFT

open StratifiedComplex FurtherTheory.PointDefects

/-- A relation that is the graph of a bijection. -/
private theorem existsUnique_equiv_of_rel {α β : Type*} {R : α → β → Prop} (h₁ : ∀ a, ∃ b, R a b)
    (h₂ : ∀ b, ∃ a, R a b) (h : ∀ {a a' b b'}, R a b → R a' b' → (a = a' ↔ b = b')) :
    ∃! e : α ≃ β, ∀ a b, e a = b ↔ R a b := by
  choose f hf using h₁
  choose g hg using h₂
  refine ⟨⟨f, g, fun a => ((h (hf a) (hg (f a))).2 rfl).symm,
    fun b => ((h (hg b) (hf (g b))).1 rfl).symm⟩, fun a b => ⟨fun h => h ▸ hf a,
      fun hb => (h (hf a) hb).1 rfl⟩, fun e he => Equiv.ext fun a => (he _ _).2 (hf a)⟩

variable {n : ℕ}

/-- The manifolds that a raised complex triangulates. -/
theorem StratifiedComplex.isLabelledTriangulation_raise_iff {c d : ℕ} {L : Fin (n + 2) → Type u}
    {P : StratifiedComplex (fun i : Fin (n + 1) => L i.succ) c} {X : Type v} [TopologicalSpace X]
    {C : ∀ j, Set (Fin j → ℝ)} {S : Stratification C d X} {k : X → Σ i : Fin (n + 1), L i.succ}
    {h : (raise P).Space ≃ₜ X} : (raise P).IsLabelledTriangulation S (Decorated.raise ∘ k) h ↔
      P.IsLabelledTriangulation S k ((raiseSpace P).trans h) := by
  refine ⟨fun H => ⟨fun x => ?_, fun {j s} hs hT x hx => ?_⟩,
    fun H => ⟨fun x => ?_, fun {j s} hs hT x hx => ?_⟩⟩
  · have h1 := H.labelAt_eq (raiseSpace P x)
    rw [labelAt, support_eq_of_faces faces_raise] at h1
    exact Option.map_injective raiseLabel_injective h1
  · exact H.hasTopCoordinates hs (isTop_raise.2 hT) (x := raiseSpace P x)
      ((support_eq_of_faces faces_raise _).trans hx)
  · have h1 := H.labelAt_eq ((raiseSpace P).symm x)
    rw [labelAt, support_eq_of_faces faces_raise]
    exact congrArg (Option.map raiseLabel) h1
  · exact H.hasTopCoordinates hs (isTop_raise.1 hT) (x := (raiseSpace P).symm x)
      ((support_eq_of_faces faces_raise _).symm.trans hx)

/-- The spheres around points are those of the data for the strata of positive dimension. -/
theorem isDefectSphere_raise_iff {D : DefectData.{u} (n + 1)}
    {P : StratifiedComplex (tail D).Label 0} :
    IsDefectSphere D.adjacency (i := 0) (raise P) ↔ (tail D).IsSphere P :=
  ⟨fun h => ⟨fun v hv => isModelledAt_tail_iff.2 (h.1 v (faces_raise.superset hv)),
      h.2.imp fun _ => equivalent_underlying_raise_iff.1⟩,
    fun h => ⟨fun v hv => isModelledAt_tail_iff.1 (h.1 v (faces_raise.subset hv)),
      h.2.imp fun _ => equivalent_underlying_raise_iff.2⟩⟩

/-- **The spheres around points as bordisms.**  For defect data of dimension at most four the
classes of complexes that may surround a point are the classes of decorated bordisms with smooth
strata, from nothing to nothing, whose underlying manifold is a sphere: exactly one bijection takes
the class of a complex to that of the bordism that it triangulates.  The adjacency maps for the
strata of these bordisms are the only ones that the data triangulate. -/
theorem existsUnique_equiv_sphereBordisms (hn : n + 1 ≤ 3) (D : DefectData.{u} (n + 2)) :
    ∃! F : (adjacencyLevel.{u} (n + 1)).Maps (tail D).Label, (tail D).IsTriangulationOf F ∧
      ∃! e : {c : Class D.Label 1 | ∃ S, Class.mk S = c ∧ IsDefectSphere D.adjacency (i := 0) S} ≃
          {f : 𝟙_ (DecoratedClosed F) ⟶ 𝟙_ (DecoratedClosed F) //
            ∃ M : DecoratedBord (𝟙_ (DecoratedClosed F)) (𝟙_ (DecoratedClosed F)),
              M.toHom = f ∧ Nonempty (M.carrier ≃ₜ UnitSphere (n + 1))},
        ∀ c f, e c = f ↔ ∃ (S : StratifiedComplex D.Label 1)
          (M : DecoratedBord (𝟙_ (DecoratedClosed F)) (𝟙_ (DecoratedClosed F)))
          (h : S.Space ≃ₜ M.carrier), Class.mk S = c.1 ∧ M.toHom = f.1 ∧
            S.IsLabelledTriangulation M.strat (Decorated.raise ∘ M.label) h := by
  have H := spheresAgreeBelow.{u} (n := n + 1) (by omega)
  obtain ⟨F, hF⟩ := (tail D).exists_isTriangulationOf H
  let a := Triangulation.empty (tail D) F
  refine ⟨F, ⟨hF, existsUnique_equiv_of_rel ?_ ?_ ?_⟩, fun F' hF' => hF'.1.unique H hF⟩
  · rintro ⟨_, S, rfl, hS⟩
    obtain ⟨P, rfl⟩ := exists_raise_eq S
    have hP : (tail D).IsSphere P := isDefectSphere_raise_iff.1 hS
    obtain ⟨M, h, hh⟩ := (triangulationsMatch hF hn).exists_decoratedBord a a (.ofComplex P hP.1)
    obtain ⟨g⟩ := hP.nonempty_homeomorph
    exact ⟨⟨M.toHom, M, rfl, ⟨h.symm.trans g⟩⟩, raise P, M, (raiseSpace P).symm.trans h, rfl, rfl,
      isLabelledTriangulation_raise_iff.2 hh.toIsLabelledTriangulation⟩
  · rintro ⟨_, M, rfl, ⟨g⟩⟩
    obtain ⟨W, h, hh⟩ := exists_defectBordism hF hn a a M
    have hW : (tail D).IsSphere W.complex := DefectData.isSphere_of_homeomorph hn (fun v hv =>
      W.isModelled v hv (by simp [DefectObj.vertices_empty]) (by simp [DefectObj.vertices_empty]))
      (h.trans g)
    exact ⟨⟨_, raise W.complex, rfl, isDefectSphere_raise_iff.2 hW⟩, raise W.complex, M,
      (raiseSpace W.complex).symm.trans h, rfl, rfl,
      isLabelledTriangulation_raise_iff.2 hh.toIsLabelledTriangulation⟩
  · rintro ⟨c, S₀, hc, hS₀⟩ ⟨c', S₁, hc', hS₁⟩ ⟨f, hf⟩ ⟨f', hf'⟩ ⟨S, M, h, rfl, rfl, hh⟩
      ⟨S', M', h', rfl, rfl, hh'⟩
    obtain ⟨P, rfl⟩ := exists_raise_eq S
    obtain ⟨P', rfl⟩ := exists_raise_eq S'
    have hP : (tail D).IsSphere P := isDefectSphere_raise_iff.1
      (FurtherNotions.DefectData.isDefectSphere_of_equivalent (class_mk_eq_mk_iff.1 hc) hS₀)
    have hP' : (tail D).IsSphere P' := isDefectSphere_raise_iff.1
      (FurtherNotions.DefectData.isDefectSphere_of_equivalent (class_mk_eq_mk_iff.1 hc') hS₁)
    have h1 := DefectBordism.toHom_eq_toHom_iff_equiv (W := .ofComplex P hP.1)
      (W' := .ofComplex P' hP'.1) (a := a.1) (b := a.1) (B := M) (B' := M') hn
      ⟨isLabelledTriangulation_raise_iff.1 hh, fun x => isEmptyElim x, fun x => isEmptyElim x⟩
      ⟨isLabelledTriangulation_raise_iff.1 hh', fun x => isEmptyElim x, fun x => isEmptyElim x⟩
    have h2 : P.Equivalent P' ↔ (DefectBordism.ofComplex (D := tail D) P hP.1).toHom =
        (DefectBordism.ofComplex (D := tail D) P' hP'.1).toHom := by
      rw [DefectBordism.toHom_eq_toHom_iff, DefectBordism.equivalent_iff_isoRelEnds]
      refine ⟨fun ⟨e⟩ => ⟨e, fun s hs => ?_, fun s hs => ?_⟩, fun ⟨e, _⟩ => ⟨e⟩⟩ <;>
        simp [mem_faces, DefectObj.empty, StratifiedComplex.empty] at hs
    refine Subtype.ext_iff.trans (Iff.trans ?_ Subtype.ext_iff.symm)
    exact class_mk_eq_mk_iff.trans (equivalent_raise.trans (h2.trans
      (h1.trans DecoratedBord.toHom_eq_toHom_iff.symm)))

end DefectTQFT
