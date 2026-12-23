/-
Isomorphism classes of bounded coherent kernels.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.EvaluationGerms
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.KernelsCoherent
import Mathlib.CategoryTheory.IsomorphismClasses

/-!
# Isomorphism classes of bounded coherent kernels

In each ambient space the isomorphism classes of bounded coherent kernels form an evaluation of
tangle diagrams, and the value of a diagram is the class of its kernel.  So once the relations
between elementary kernels hold in large ambient spaces, isotopic diagrams have isomorphic kernels
in large ambient spaces, and the kernel of a stack is the convolution of the two kernels.

## Main results

* `CautisKamnitzer.kernelClass_tangleKernel`
* `CautisKamnitzer.eventually_tangleKernel_iso_of_isotopic`
* `CautisKamnitzer.eventually_tangleKernel_stack_iso`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry GradedRingDiagram Limits

open ZeroObject

namespace CautisKamnitzer

variable (w : Fin 2 → ℤ) (N : ℕ)

/-- Bounded coherent kernels from `a` points to `b` points in blocks of length `N`. -/
abbrev CoherentKernel (a b : ℕ) : Type 1 := ∀ (ha : a ≤ N) (hb : b ≤ N),
  BoundedCoherentDerived ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w))

/-- Their isomorphism classes. -/
abbrev KernelClass (a b : ℕ) : Type 1 := ∀ (ha : a ≤ N) (hb : b ≤ N),
  Quotient (isIsomorphicSetoid
    (BoundedCoherentDerived ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w))))

variable {w N}

/-- The class of a kernel. -/
def kernelClass {a b : ℕ} (f : CoherentKernel w N a b) : KernelClass w N a b :=
  fun ha hb => Quotient.mk _ (f ha hb)

/-- Kernels with equal classes are isomorphic. -/
theorem nonempty_iso_of_kernelClass_eq {a b : ℕ} {f g : CoherentKernel w N a b}
    (h : kernelClass f = kernelClass g) (ha : a ≤ N) (hb : b ≤ N) :
    Nonempty ((f ha hb).obj ≅ (g ha hb).obj) :=
  let ⟨e⟩ := Quotient.exact (congrFun (congrFun h ha) hb)
  ⟨(isBoundedCoherent _).ι.mapIso e⟩

/-- Isomorphic kernels have equal classes. -/
theorem kernelClass_eq {a b : ℕ} {f g : CoherentKernel w N a b}
    (h : ∀ ha hb, Nonempty ((f ha hb).obj ≅ (g ha hb).obj)) : kernelClass f = kernelClass g :=
  funext fun ha => funext fun hb => Quotient.sound
    (let ⟨e⟩ := h ha hb; ⟨ObjectProperty.isoMk _ e⟩)

variable (w N) in
/-- The kernel of the identity. -/
def unitKernel (k : ℕ) : CoherentKernel w N k k := fun ha _ =>
  ⟨(DerivedCategory.singleFunctor _ 0).obj (diagonalSheaf ha 2 w),
    isBoundedCoherent_singleFunctor (isCoherent_diagonalSheaf ha 2 w) 0⟩

/-- The composite of kernels, zero when the middle variety does not fit. -/
def composeKernels {a b c : ℕ} (Q : CoherentKernel w N b c) (P : CoherentKernel w N a b) :
    CoherentKernel w N a c := fun ha hc =>
  if hb : b ≤ N then
    letI := wordOrder b
    ⟨((convolution (chartDiagram ha 2 w) (chartDiagram hb 2 w) (chartDiagram hc 2 w)).obj
        (Q hb hc).obj).obj (P ha hb).obj,
      isBoundedCoherent_convolution hb 2 w (isPolynomialLocalization_chartDiagram ha 2 w)
        (isPolynomialLocalization_chartDiagram hc 2 w) (Q hb hc).property (P ha hb).property⟩
  else ⟨0, (isBoundedCoherent _).prop_of_isZero (isZero_zero _)⟩

/-- The composite of classes. -/
def composeClasses {a b c : ℕ} (Q : KernelClass w N b c) (P : KernelClass w N a b) :
    KernelClass w N a c := fun ha hc =>
  if hb : b ≤ N then
    Quotient.map₂ (sa := isIsomorphicSetoid _) (sb := isIsomorphicSetoid _)
      (sc := isIsomorphicSetoid _)
      (fun (K : BoundedCoherentDerived ((chartDiagram hb 2 w).prod (chartDiagram hc 2 w)))
          (L : BoundedCoherentDerived ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w))) =>
        letI := wordOrder b
        (⟨((convolution (chartDiagram ha 2 w) (chartDiagram hb 2 w) (chartDiagram hc 2 w)).obj
            K.obj).obj L.obj,
          isBoundedCoherent_convolution hb 2 w (isPolynomialLocalization_chartDiagram ha 2 w)
            (isPolynomialLocalization_chartDiagram hc 2 w) K.property L.property⟩ :
          BoundedCoherentDerived ((chartDiagram ha 2 w).prod (chartDiagram hc 2 w))))
      (fun {_ K'} ⟨e⟩ {L _} ⟨e'⟩ =>
        letI := wordOrder b
        ⟨ObjectProperty.isoMk _
          (((convolution (chartDiagram ha 2 w) (chartDiagram hb 2 w) (chartDiagram hc 2 w)).mapIso
              ((isBoundedCoherent _).ι.mapIso e)).app L.obj ≪≫
            ((convolution (chartDiagram ha 2 w) (chartDiagram hb 2 w) (chartDiagram hc 2 w)).obj
              K'.obj).mapIso ((isBoundedCoherent _).ι.mapIso e'))⟩)
      (Q hb hc) (P ha hb)
  else Quotient.mk _ ⟨0, (isBoundedCoherent _).prop_of_isZero (isZero_zero _)⟩

theorem kernelClass_composeKernels {a b c : ℕ} (Q : CoherentKernel w N b c)
    (P : CoherentKernel w N a b) :
    kernelClass (composeKernels Q P) = composeClasses (kernelClass Q) (kernelClass P) := by
  funext ha hc
  by_cases hb : b ≤ N <;> simp [kernelClass, composeKernels, composeClasses, hb]

variable (w N)

/-- The kernel of a cap, with its coherence. -/
def capCoherent (k : ℕ) (i : Fin (k + 1)) : CoherentKernel w N k (k + 2) := fun ha hb =>
  ⟨capKernel w ha hb i, isBoundedCoherent_capKernel w ha hb i⟩

/-- The kernel of a cup, with its coherence. -/
def cupCoherent (k : ℕ) (i : Fin (k + 1)) : CoherentKernel w N (k + 2) k := fun ha hb =>
  ⟨cupKernel w ha hb i, isBoundedCoherent_cupKernel w ha hb i⟩

/-- The kernel of a crossing, with its coherence. -/
def crossingCoherent (l : Fin 4) (k : ℕ) (i : Fin (k + 1)) : CoherentKernel w N (k + 2) (k + 2) :=
  fun ha _ => ⟨crossingKernel w ha l i, isBoundedCoherent_crossingKernel w ha l i⟩

variable {u v : List Bool}

/-- The kernel of a diagram, with its coherence. -/
def diagramKernel (D : TangleDiagram u v) : CoherentKernel w N v.length u.length :=
  D.evaluate (unitKernel w N) (@composeKernels w N) (capCoherent w N) (cupCoherent w N)
    (crossingCoherent w N)

/-- It is the kernel of the diagram. -/
theorem diagramKernel_obj (D : TangleDiagram u v) (hv : v.length ≤ N) (hu : u.length ≤ N) :
    (diagramKernel w N D hv hu).obj = tangleKernel w D N hv hu := by
  refine congrFun (congrFun (Evaluation.evaluate_map (K := CoherentKernel w N)
    (one := unitKernel w N) (conv := @composeKernels w N) (cap := capCoherent w N)
    (cup := cupCoherent w N) (cross := crossingCoherent w N)
    (K' := fun a b => ∀ (ha : a ≤ N) (hb : b ≤ N),
      DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules)
    (fun {_ _} f ha hb => (f ha hb).obj) _
    (fun {a b c} Q P ha hc =>
      if hb : b ≤ N then
        letI := wordOrder b
        ((convolution (chartDiagram ha 2 w) (chartDiagram hb 2 w) (chartDiagram hc 2 w)).obj
          (Q hb hc)).obj (P ha hb)
      else 0)
    (fun _ => rfl) (fun {a b c} f g => ?_) D) hv) hu
  funext ha hc
  by_cases hb : b ≤ N <;> simp [composeKernels, hb]

/-- The class of the kernel of a diagram is its value in classes. -/
theorem kernelClass_tangleKernel (D : TangleDiagram u v) :
    kernelClass (diagramKernel w N D) =
      D.evaluate (K := KernelClass w N) (fun k => kernelClass (unitKernel w N k))
        (@composeClasses w N) (fun k i => kernelClass (capCoherent w N k i))
        (fun k i => kernelClass (cupCoherent w N k i))
        (fun l k i => kernelClass (crossingCoherent w N l k i)) :=
  Evaluation.evaluate_map (K := CoherentKernel w N) (one := unitKernel w N)
    (conv := @composeKernels w N) (cap := capCoherent w N) (cup := cupCoherent w N)
    (cross := crossingCoherent w N) (K' := KernelClass w N) (fun {_ _} f => kernelClass f) _
    (@composeClasses w N) (fun _ => rfl) kernelClass_composeKernels D

/-- The relations between the classes of elementary kernels hold in large ambient spaces. -/
abbrev EventualKernelRelations : Prop :=
  Evaluation.EventualRelations Filter.atTop (K := KernelClass w)
    (fun N k => kernelClass (unitKernel w N k)) (fun N => @composeClasses w N)
    (fun N k i => kernelClass (capCoherent w N k i))
    (fun N k i => kernelClass (cupCoherent w N k i))
    (fun N l k i => kernelClass (crossingCoherent w N l k i))

variable {w}

/-- **Isotopic diagrams have isomorphic kernels in large ambient spaces.** -/
theorem eventually_tangleKernel_iso_of_isotopic (R : EventualKernelRelations w)
    {D D' : TangleDiagram u v} (h : D.Isotopic D') :
    ∀ᶠ N in Filter.atTop, ∀ (hv : v.length ≤ N) (hu : u.length ≤ N),
      Nonempty (tangleKernel w D N hv hu ≅ tangleKernel w D' N hv hu) := by
  filter_upwards [R.eventually_evaluate_eq_of_isotopic h] with N hN hv hu
  rw [← kernelClass_tangleKernel, ← kernelClass_tangleKernel] at hN
  rw [← diagramKernel_obj w N D hv hu, ← diagramKernel_obj w N D' hv hu]
  exact nonempty_iso_of_kernelClass_eq hN hv hu

/-- **The kernel of a stack is the convolution of the two kernels in large ambient spaces.** -/
theorem eventually_tangleKernel_stack_iso (R : EventualKernelRelations w) {m : List Bool}
    (T : TangleDiagram u m) (T' : TangleDiagram m v) :
    ∀ᶠ N in Filter.atTop, ∀ (hv : v.length ≤ N) (hm : m.length ≤ N) (hu : u.length ≤ N),
      letI := wordOrder m.length
      Nonempty (tangleKernel w (T.stack T') N hv hu ≅
        ((convolution (chartDiagram hv 2 w) (chartDiagram hm 2 w) (chartDiagram hu 2 w)).obj
          (tangleKernel w T N hm hu)).obj (tangleKernel w T' N hv hm)) := by
  filter_upwards [R.eventually_evaluate_eq_conv_of_stack T T'] with N hN hv hm hu
  rw [← kernelClass_tangleKernel, ← kernelClass_tangleKernel, ← kernelClass_tangleKernel,
    ← kernelClass_composeKernels] at hN
  have := nonempty_iso_of_kernelClass_eq hN hv hu
  rw [diagramKernel_obj] at this
  simp only [composeKernels, dif_pos hm, diagramKernel_obj] at this
  exact this

end CautisKamnitzer

end
