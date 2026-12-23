import Canon.Lemmas.ComplementaryLemmas.WeilPairing.Factor

/-!
# The character of a symmetry of a covering on the line bundles that it trivialises

Let `q : X ⟶ Y` be a morphism of schemes and `t : X ⟶ X` a morphism over `Y` that fixes the global
functions of `X`. For a class `c` of line bundles on `Y` with trivial inverse image on `X`, a
trivialisation of this inverse image is multiplied by `t` with an invertible function that depends
on `c` and `t` only. It is multiplicative in both, and compatible with inverse images.

## Main definitions and results

* `ComplementaryLemmas.WeilPairing.classFactor`: the invertible function.
* `ComplementaryLemmas.WeilPairing.classFactor_mk`: its value by any trivialisation.
* `ComplementaryLemmas.WeilPairing.classFactor_mul`, `ComplementaryLemmas.WeilPairing.classFactor_comp`: it is
  multiplicative.
* `ComplementaryLemmas.WeilPairing.classFactor_base`: it is compatible with inverse images.
-/

universe u

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
  AlgebraicGeometry.Scheme.Modules

noncomputable section

namespace ComplementaryLemmas.WeilPairing

variable {X Y : Scheme.{u}} {q : X ⟶ Y} {s t : X ⟶ X}

theorem exists_triv {c : Y.LineClass} (hc : LineClass.pullback q c = 1) :
    ∃ (L : Y.Modules) (hL : L.IsInvertible), LineClass.mk L hL = c ∧
      Nonempty ((pullback q).obj L ≅ SheafOfModules.unit X.ringCatSheaf) := by
  obtain ⟨L, hL, rfl⟩ := LineClass.mk_surjective c
  exact ⟨L, hL, rfl, LineClass.mk_eq_one_iff.1 hc⟩

/-- The invertible function by which a morphism `t` over `Y` multiplies the trivialisations of the
inverse image of a line bundle of class `c`. -/
def classFactor (ht : t ≫ q = q) {c : Y.LineClass} (hc : LineClass.pullback q c = 1) : Γ(X, ⊤)ˣ :=
  factor ht (exists_triv hc).choose_spec.choose_spec.2.some

/-- **The factor of a class is the factor of any trivialisation** of any line bundle of the class,
if `t` fixes the global functions. -/
theorem classFactor_mk (ht : t ≫ q = q) (ht' : ∀ a : Γ(X, ⊤), t.appTop a = a) {L : Y.Modules}
    (hL : L.IsInvertible) (e : (pullback q).obj L ≅ SheafOfModules.unit X.ringCatSheaf)
    (hc : LineClass.pullback q (LineClass.mk L hL) = 1) : classFactor ht hc = factor ht e := by
  obtain ⟨i⟩ := LineClass.mk_eq_mk_iff.1 (exists_triv hc).choose_spec.choose_spec.1.symm
  rw [classFactor, ← factor_mapIso hL ht i]
  exact factor_congr hL ht ht' _ _

theorem classFactor_congr (ht : t ≫ q = q) {c c' : Y.LineClass} (h : c = c')
    (hc : LineClass.pullback q c = 1) (hc' : LineClass.pullback q c' = 1) :
    classFactor ht hc = classFactor ht hc' := by
  subst h
  rfl

/-- The factor is multiplicative in the class. -/
theorem classFactor_mul (ht : t ≫ q = q) (ht' : ∀ a : Γ(X, ⊤), t.appTop a = a)
    {c d : Y.LineClass} (hc : LineClass.pullback q c = 1) (hd : LineClass.pullback q d = 1)
    (hcd : LineClass.pullback q (c * d) = 1) :
    classFactor ht hcd = classFactor ht hc * classFactor ht hd := by
  obtain ⟨L, hL, rfl, ⟨e⟩⟩ := exists_triv hc
  obtain ⟨M, hM, rfl, ⟨e'⟩⟩ := exists_triv hd
  rw [classFactor_mk ht ht' hL e, classFactor_mk ht ht' hM e', ← factor_tensorTriv hL hM]
  exact classFactor_mk ht ht' (hL.tensorObj hM) (tensorTriv hL hM e e') hcd

/-- The factor is multiplicative in the morphism. -/
theorem classFactor_comp (hs : s ≫ q = q) (hs' : ∀ a : Γ(X, ⊤), s.appTop a = a) (ht : t ≫ q = q)
    (ht' : ∀ a : Γ(X, ⊤), t.appTop a = a) (hst : (s ≫ t) ≫ q = q) {c : Y.LineClass}
    (hc : LineClass.pullback q c = 1) :
    classFactor hst hc = classFactor hs hc * classFactor ht hc := by
  obtain ⟨L, hL, rfl, ⟨e⟩⟩ := exists_triv hc
  rw [classFactor_mk hs hs' hL e, classFactor_mk ht ht' hL e, classFactor_mk hst
    (fun a => by rw [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply, ht', hs']) hL e]
  refine Units.ext ?_
  rw [factor_comp hL hs ht hst, hs', Units.val_mul]

/-- **The factor is compatible with inverse images.** -/
theorem classFactor_base {X' Y' : Scheme.{u}} {q' : X' ⟶ Y'} {t' : X' ⟶ X'} {g : X' ⟶ X}
    {h : Y' ⟶ Y} (hs : g ≫ q = q' ≫ h) (ht : t ≫ q = q) (hta : ∀ a : Γ(X, ⊤), t.appTop a = a)
    (ht' : t' ≫ q' = q') (hta' : ∀ a : Γ(X', ⊤), t'.appTop a = a) (htt : t' ≫ g = g ≫ t)
    {c : Y.LineClass} (hc : LineClass.pullback q c = 1)
    (hc' : LineClass.pullback q' (LineClass.pullback h c) = 1) :
    classFactor ht' hc' = Units.map g.appTop.hom.toMonoidHom (classFactor ht hc) := by
  obtain ⟨L, hL, rfl, ⟨e⟩⟩ := exists_triv hc
  refine (classFactor_mk ht' hta' (hL.pullback h) (baseTriv hs e) hc').trans ?_
  rw [classFactor_mk ht hta hL e]
  exact Units.ext (factor_baseTriv hL hs ht ht' htt e)

end ComplementaryLemmas.WeilPairing
