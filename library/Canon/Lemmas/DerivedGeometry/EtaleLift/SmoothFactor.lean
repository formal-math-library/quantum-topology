import Canon.Lemmas.DerivedGeometry.EtaleLift.SmoothLifts
import Canon.Lemmas.InfinityCat.CompactObjects.CommaComponents

/-!
# Factorisations through a smooth map of animated algebras

When animated algebras are equivalent to dg algebras, classes of maps out of the target of a smooth
map are the same as classes of maps out of its source with a compatible map on `π₀`.

## Main results

* `DerivedGeometry.animatedAlgebras.exists_factor_of_isSmooth`: existence, with its `π₀`.
* `DerivedGeometry.animatedAlgebras.edgeClass_eq_of_isSmooth`: uniqueness.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat
open SSet.Truncated.HomotopyCategory (homMk)
open SSet (edgeClass)

noncomputable section

namespace InfinityCat

/-- Every edge is the component of an arrow. -/
theorem exists_arrow_component {C : SSet.{u}} {A B : C _⦋0⦌} (g : Edge A B) :
    ∃ β : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌,
      (arrowEnd C 0).app _ β = A ∧ (arrowEnd C 1).app _ β = B ∧ ihomEdge β = g.edge := by
  obtain ⟨β, hβ⟩ := exists_ihomEdge_eq g.edge
  let c := MapEdge.component (evalHomotopy C (𝟙 _))
    (ι₀_evalHomotopy (C := C) (𝟙 (Δ[1] : SSet.{u}))) (ι₁_evalHomotopy (C := C) (𝟙 (Δ[1] : SSet.{u})))
    β
  have hc : c.edge = g.edge := (component_evalHomotopy β).trans hβ
  exact ⟨β, c.src_eq.symm.trans ((congrArg _ hc).trans g.src_eq),
    c.tgt_eq.symm.trans ((congrArg _ hc).trans g.tgt_eq), hβ⟩

/-- The edge of an arrow between given ends gives its class. -/
theorem edgeClass_eq_arrowHom {C : SSet.{u}} [Quasicategory C]
    (β : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) {A : C _⦋0⦌}
    (g : Edge A ((arrowEnd C 1).app _ β)) (hA : (arrowEnd C 0).app _ β = A)
    (h : ihomEdge β = g.edge) :
    edgeClass g = eqToHom (congrArg hoObj hA.symm) ≫ (arrowHom C).app (hoObj β) := by
  subst hA
  refine Eq.trans ?_ (Category.id_comp _).symm
  exact congrArg (fun d : Edge _ _ => homMk d.toTruncated)
    (Edge.ext (h.symm.trans (component_evalHomotopy β).symm))

variable {D : Type (u + 1)} [Category.{u} D] {C : SSet.{u + 1}} [Quasicategory C]
  {p : C ⟶ (nerve D : SSet.{u + 1})}

/-- An arrow through which maps of arrows lift gives factorisations. -/
theorem LiftsArrowMaps.exists_factor {α : ((ihom (Δ[1] : SSet.{u + 1})).obj C) _⦋0⦌}
    (hl : LiftsArrowMaps p (hoObj α)) {A B X : C _⦋0⦌} (e : Edge A B) (g : Edge A X)
    (hA : (arrowEnd C 0).app _ α = A) (hB : (arrowEnd C 1).app _ α = B)
    (hα : ihomEdge α = e.edge) (φ : nerveEquiv (p.app _ B) ⟶ nerveEquiv (p.app _ X))
    (h : nerve.homEquiv (e.map p) ≫ φ = nerve.homEquiv (g.map p)) :
    ∃ c : Edge B X, edgeClass e ≫ edgeClass c = edgeClass g ∧
      nerve.homEquiv (c.map p) = φ := by
  obtain ⟨β, hA', hX, hβ⟩ := exists_arrow_component g
  subst hA hB hX
  let b := (nerve.homEquiv (C := D)).symm φ
  have hcomm : edgeClass (e.map p) ≫ edgeClass b = edgeClass (g.map p) := by
    obtain ⟨g₀, ⟨s⟩⟩ := InfinityCat.exists_compStruct (e.map p) b
    obtain rfl : g₀ = g.map p := nerve.homEquiv.injective
      ((nerve.homEquiv_comp s).symm.trans
        ((congrArg (_ ≫ ·) (Equiv.apply_symm_apply _ φ)).trans h))
    exact (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨s⟩
  have he := (edgeClass_eq_arrowHom α e rfl hα).trans (Category.id_comp _)
  have hg := edgeClass_eq_arrowHom β g hA' hβ
  obtain ⟨m, hm, hm'⟩ := hl.1 (hoObj β) (eqToHom (congrArg hoObj hA'.symm)) (edgeClass b) (by
    rw [← Functor.map_comp]
    refine ((congrArg (· ≫ edgeClass b) (congrArg (hoFunctor.map p).toFunctor.map he.symm)).trans
      hcomm).trans ?_
    exact congrArg (hoFunctor.map p).toFunctor.map hg)
  obtain ⟨c, hc⟩ := TwoCells.exists_homMk_eq ((hoFunctor.map (arrowEnd C 1)).toFunctor.map m)
  refine ⟨c, ?_, ?_⟩
  · exact (congrArg (· ≫ edgeClass c) he).trans ((congrArg (_ ≫ ·) hc).trans
      (((arrowHom C).naturality m).symm.trans ((congrArg (· ≫ _) hm).trans hg.symm)))
  · refine (congrArg nerve.homEquiv (edge_eq_of_homMk_eq.{u + 1, u} (c.map p) b ?_)).trans
      (Equiv.apply_symm_apply _ φ)
    exact (congrArg (hoFunctor.map p).toFunctor.map hc).trans hm'

/-- An arrow through which maps of arrows lift is an epimorphism up to images. -/
theorem LiftsArrowMaps.edgeClass_eq {α : ((ihom (Δ[1] : SSet.{u + 1})).obj C) _⦋0⦌}
    (hl : LiftsArrowMaps p (hoObj α)) {A B X : C _⦋0⦌} (e : Edge A B)
    (hA : (arrowEnd C 0).app _ α = A) (hB : (arrowEnd C 1).app _ α = B)
    (hα : ihomEdge α = e.edge) (c c' : Edge B X)
    (h : edgeClass e ≫ edgeClass c = edgeClass e ≫ edgeClass c')
    (h₀ : nerve.homEquiv (c.map p) = nerve.homEquiv (c'.map p)) :
    edgeClass c = edgeClass c' := by
  obtain ⟨g, hg⟩ := TwoCells.exists_homMk_eq (edgeClass e ≫ edgeClass c)
  obtain ⟨β, hA', hX, hβ⟩ := exists_arrow_component g
  subst hA hB hX
  have he := (edgeClass_eq_arrowHom α e rfl hα).trans (Category.id_comp _)
  have hg' := edgeClass_eq_arrowHom β g hA' hβ
  have hsq : ∀ d : Edge ((arrowEnd C 1).app _ α) ((arrowEnd C 1).app _ β),
      edgeClass e ≫ edgeClass d = edgeClass e ≫ edgeClass c →
      (arrowHom C).app (hoObj α) ≫ edgeClass d =
        eqToHom (congrArg hoObj hA'.symm) ≫ (arrowHom C).app (hoObj β) := fun d hd =>
    ((congrArg (· ≫ edgeClass d) he.symm).trans (hd.trans hg.symm)).trans hg'
  obtain ⟨m, hm₀, hm₁⟩ := exists_map_arrows_of_comm (A := hoObj α) (A' := hoObj β)
    (eqToHom (congrArg hoObj hA'.symm)) (edgeClass c) (hsq c rfl)
  obtain ⟨m', hm₀', hm₁'⟩ := exists_map_arrows_of_comm (A := hoObj α) (A' := hoObj β)
    (eqToHom (congrArg hoObj hA'.symm)) (edgeClass c') (hsq c' h.symm)
  have hc : c.map p = c'.map p := nerve.homEquiv.injective h₀
  have hmm := hl.2 (hoObj β) m m' (hm₀.trans hm₀'.symm)
    (((congrArg (hoFunctor.map p).toFunctor.map hm₁).trans
      (congrArg edgeClass hc :)).trans (congrArg (hoFunctor.map p).toFunctor.map hm₁').symm)
  exact hm₁.symm.trans ((congrArg _ hmm).trans hm₁')

end InfinityCat

namespace DerivedGeometry.animatedAlgebras

variable {k : Type u} [Field k] [CharZero k]

/-- **Factorisations through a smooth map**, with their maps on `π₀`. -/
theorem exists_factor_of_isSmooth (hT : InfinityCat.IsEquivalence (toAnimated k))
    {A B X : (animatedAlgebras k) _⦋0⦌} (e : Edge A B) (he : IsSmooth e.edge) (g : Edge A X)
    (φ : nerveEquiv ((piZero k).app _ B) ⟶ nerveEquiv ((piZero k).app _ X))
    (h : nerve.homEquiv (e.map (piZero k)) ≫ φ = nerve.homEquiv (g.map (piZero k))) :
    ∃ c : Edge B X, edgeClass e ≫ edgeClass c = edgeClass g ∧
      nerve.homEquiv (c.map (piZero k)) = φ := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨α, hA, hB, hα⟩ := exists_arrow_component e
  exact (liftsArrowMaps_of_isSmooth hT α
    (by rw [← ihomEdge_eq_yonedaEquiv_homOfVertex, hα]; exact he)).exists_factor e g hA hB hα φ h

/-- **Maps out of the target of a smooth map are determined by their composites and `π₀`.** -/
theorem edgeClass_eq_of_isSmooth (hT : InfinityCat.IsEquivalence (toAnimated k))
    {A B X : (animatedAlgebras k) _⦋0⦌} (e : Edge A B) (he : IsSmooth e.edge) (c c' : Edge B X)
    (h : edgeClass e ≫ edgeClass c = edgeClass e ≫ edgeClass c')
    (h₀ : nerve.homEquiv (c.map (piZero k)) = nerve.homEquiv (c'.map (piZero k))) :
    edgeClass c = edgeClass c' := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨α, hA, hB, hα⟩ := exists_arrow_component e
  exact (liftsArrowMaps_of_isSmooth hT α
    (by rw [← ihomEdge_eq_yonedaEquiv_homOfVertex, hα]; exact he)).edgeClass_eq e hA hB hα c c' h h₀

end DerivedGeometry.animatedAlgebras

end
