/-
Vertices of the system of a based manifold over stages.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.StageAnalytic
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.StronglyAdmissibleInvariant
import Canon.Lemmas.FloerAnalysis.Naturality.Reachable
import Canon.Lemmas.HeegaardFloer.Proofs.StronglyAdmissibleExists

/-!
# Vertices over stages

A based manifold is a closed oriented manifold, and the diagram of a vertex, with at least one
circle of each kind, is a stage of it.  A vertex is over a stage when its embedded diagram is that
of the stage.  Over a stage at the basepoint which is strongly admissible there is a vertex, once
generic paths exist.

## Main definitions

* `FloerAnalysis.BasedThreeManifold.toClosed X`: the closed oriented manifold.
* `FloerAnalysis.MOV.Stage.IsOver A D`: the diagram `D` is embedded as the stage `A`.
* `FloerAnalysis.FloerVertex.stage n hg`: the stage of a vertex of positive genus.

## Main results

* `FloerAnalysis.FloerVertex.isOver_stage`: a vertex is over its stage.
* `FloerAnalysis.MOV.Stage.exists_vertex_over`: vertices over stages.
-/

open Set Function Topology Canon HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis

/-- The closed oriented manifold under a based manifold. -/
@[reducible] def BasedThreeManifold.toClosed (X : BasedThreeManifold) :
    Canon.ClosedOrientedManifold 3 where
  carrier := X.carrier
  orientation := X.orientation.toOther

variable {X : BasedThreeManifold}

/-- The diagram `D` is embedded in the manifold as the stage `A`: it has the handlebodies at the
side, the circles as sets and the basepoint. -/
structure MOV.Stage.IsOver (A : MOV.Stage X.toClosed) (D : AnalyticDiagram X.orientation) :
    Prop where
  /-- The lower handlebody is the closure of the side. -/
  lowerBody_eq : D.lowerBody = closure A.side
  /-- The upper handlebody is the rest. -/
  upperBody_eq : D.upperBody = A.sideᶜ
  /-- The lower circles are those of the stage. -/
  lower_eq : (range fun i => range (D.inclusion ∘ D.lower i)) =
    range fun i => range (A.map ∘ A.diagram.lower i)
  /-- The upper circles are those of the stage. -/
  upper_eq : (range fun i => range (D.inclusion ∘ D.upper i)) =
    range fun i => range (A.map ∘ A.diagram.upper i)
  /-- The basepoint is that of the stage. -/
  basepoint_eq : A.map '' range A.diagram.w = {D.inclusion D.basepoint}

namespace FloerVertex

variable {f : Flavour} {s : X.SpinClass} (n : FloerVertex X f s)

/-- The stage of a vertex of positive genus. -/
def stage (hg : 0 < n.diagram.genus) : MOV.Stage X.toClosed :=
  MOV.Stage.ofDiagram (D := AnalyticBridge.pointed n.diagram (by omega)) (ι := n.diagram.inclusion)
    rfl n.diagram.isDiagram

/-- A vertex is over its stage. -/
theorem isOver_stage (hg : 0 < n.diagram.genus) : (n.stage hg).IsOver n.diagram where
  lowerBody_eq := by
    show _ = closure (interior n.diagram.lowerBody)
    exact (MOV.closure_interior_fst (M := X.toClosed)
      n.diagram.isDiagram.complexStructure.isHeegaardSplitting).1.symm
  upperBody_eq := by
    show _ = (interior n.diagram.lowerBody)ᶜ
    rw [MOV.interior_fst_eq n.diagram.isDiagram.complexStructure.isHeegaardSplitting, compl_compl]
  lower_eq := rfl
  upper_eq := rfl
  basepoint_eq := by
    show n.diagram.inclusion '' range (fun _ : Fin 1 => n.diagram.basepoint) = _
    rw [range_const, image_singleton]

end FloerVertex

namespace MOV.Stage

variable {s : X.SpinClass}

/-- A property of two families does not depend on the name of their index. -/
theorem property_cast {Y : Type*} {n n' : ℕ} (e : n' = n)
    (P : ∀ m : ℕ, (Fin m → Circle → Y) → (Fin m → Circle → Y) → Prop)
    {a b : Fin n → Circle → Y} (h : P n a b) :
    P n' (fun i => a (Fin.cast e i)) fun i => b (Fin.cast e i) := by
  subst e
  exact h

/-- A property of three families does not depend on the name of their index. -/
theorem property_cast₃ {Y : Type*} {n n' : ℕ} (e : n' = n)
    (P : ∀ m : ℕ, (Fin m → Circle → Y) → (Fin m → Circle → Y) → (Fin m → Circle → Y) → Prop)
    {a b c : Fin n → Circle → Y} (h : P n a b c) :
    P n' (fun i => a (Fin.cast e i)) (fun i => b (Fin.cast e i)) fun i => c (Fin.cast e i) := by
  subst e
  exact h

/-- **Vertices over stages.**  Over a stage at the basepoint which is strongly admissible for a
structure there is a vertex in every flavour, on a diagram admissible in every flavour, when
every diagram has a generic path. -/
theorem exists_vertex_over (A : Stage X.toClosed)
    (hA : A.IsStronglyAdmissibleFor X.orientation s)
    (hw : A.map '' range A.diagram.w = {X.basepoint}) (f : Flavour)
    (hgen : ∀ D : AnalyticDiagram X.orientation, (GenericPaths D).Nonempty) :
    ∃ n : FloerVertex X f s,
      A.IsOver n.diagram ∧ ∀ f', n.diagram.IsAdmissibleFor f' s := by
  obtain ⟨hside, hadm, hstrong⟩ := hA
  obtain ⟨S, _, _, _, oS, C, d, hlev, hsm⟩ := A.exists_isSmoothDiagram hside
  set m₀ : Fin A.diagram.k := Fin.cast A.k_eq_one.symm 0
  have hle : ∀ γ : Circle → A.diagram.Surface, (Diag.level C ∘ (d ∘ γ)) = A.map ∘ γ :=
    fun γ => funext fun u => hlev _
  have hs : Subsingleton (Fin A.diagram.k) := by rw [A.k_eq_one]; infer_instance
  have hrw : range A.diagram.w = {A.diagram.w m₀} :=
    Subset.antisymm (range_subset_iff.2 fun m => congrArg A.diagram.w (hs.elim m _))
      (singleton_subset_iff.2 (mem_range_self _))
  have hcast : ∀ (a : Fin A.diagram.d → Circle → X.carrier),
      (range fun i => range (a (Fin.cast A.d_eq_genus_add_one_sub_one.symm i))) =
        range fun i => range (a i) := fun a =>
    (finCongr A.d_eq_genus_add_one_sub_one.symm).surjective.range_comp fun i => range (a i)
  have hA' : Manifold3.IsAdmissibleDiagram (closure A.side ∩ A.sideᶜ)
      (fun i => Diag.level C ∘ (d ∘ A.diagram.lower (Fin.cast A.d_eq_genus_add_one_sub_one.symm i)))
      (fun i => Diag.level C ∘ (d ∘ A.diagram.upper (Fin.cast A.d_eq_genus_add_one_sub_one.symm i)))
      (range (Diag.level C ∘ fun _ : Fin 1 => d (A.diagram.w m₀))) := by
    have key := (Manifold3.isAdmissibleDiagram_image_iff A.placed.isEmbedding (S := univ)
      (b := range A.diagram.w) (α := A.diagram.lower) (β := A.diagram.upper)).2 hadm
    rw [image_univ, A.placed.range_eq, A.isOpen_side.frontier_eq, hrw, image_singleton] at key
    simp only [hle]
    rw [show range (Diag.level C ∘ fun _ : Fin 1 => d (A.diagram.w m₀)) =
        {A.map (A.diagram.w m₀)} from by simp [Set.range_comp, hlev, Set.range_const]]
    exact property_cast A.d_eq_genus_add_one_sub_one.symm
      (fun _ a b => Manifold3.IsAdmissibleDiagram _ a b _) key
  obtain ⟨D, -, hD, hQ, -⟩ := hsm.exists_analyticDiagram hA'
  simp only [hle, show Diag.level C (d (A.diagram.w m₀)) = A.map (A.diagram.w m₀) from hlev _] at hQ
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hQ (fun _ H H' a b z => H = closure A.side ∧ H' = A.sideᶜ ∧
      (range fun i => range (a i)) = (range fun i => range (A.map ∘ A.diagram.lower i)) ∧
      (range fun i => range (b i)) = (range fun i => range (A.map ∘ A.diagram.upper i)) ∧
      A.map '' range A.diagram.w = {z})
    ⟨rfl, rfl, hcast fun i => A.map ∘ A.diagram.lower i, hcast fun i => A.map ∘ A.diagram.upper i,
      by rw [hrw, image_singleton]⟩
  have hover : A.IsOver D := ⟨h₁, h₂, h₃, h₄, h₅⟩
  have hstr : IsStronglyAdmissible X.orientation D.lowerBody D.upperBody
      (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
      (D.inclusion D.basepoint) s :=
    hQ (fun n H H' a b z => IsStronglyAdmissible X.orientation H H' a b z s)
      (property_cast A.d_eq_genus_add_one_sub_one.symm
        (fun _ a b => IsStronglyAdmissible X.orientation _ _ a b _ s) (hstrong m₀))
  have hadm' : ∀ f', D.IsAdmissibleFor f' s := fun f' =>
    ⟨fun _ => hstr, fun _ => AnalyticAdmissible.isWeaklyAdmissible_of_isAdmissible hD s⟩
  obtain ⟨J, hJ⟩ := hgen D
  exact ⟨⟨D, J, singleton_eq_singleton_iff.1 (hover.basepoint_eq.symm.trans hw), hadm' f, hJ⟩,
    hover, hadm'⟩

end MOV.Stage

end FloerAnalysis

end
