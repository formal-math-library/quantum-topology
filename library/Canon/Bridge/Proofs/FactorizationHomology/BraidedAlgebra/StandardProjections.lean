/-
The standard identifications followed by projections to one plane.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.StandardCells
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.StripStages

/-!
# Projections of the standard identifications

Followed by the projection to one plane, the identifications at the selections, at the operations
on one side and at the exchange are the identifications at the selected planes followed by the
operations.

## Main results

* `HalfPlane.ValComparison.first_zero`, `mulLeft_zero`, `mulRight_one`, `unitLeft_one`, …
-/

universe w u₀

open CategoryTheory MonoidalCategory InfinityCat InfinityCat.OperadicNerve Canon

noncomputable section

namespace FactorizationHomology.Bridge

open Disk2Op

theorem firstTwoHom_eq_pick : firstTwoHom.{u₀} = pick (firstTwo 1) := by
  refine Subtype.ext (funext fun i => ?_)
  fin_cases i
  · exact (pickComponent_apply (firstTwo_injective 1) 0).symm
  · exact (pickComponent_apply (firstTwo_injective 1) 1).symm
  · exact (pickComponent_eq_inl (σ := firstTwo 1) (i := (2 : Fin 3))
      (fun j => by fin_cases j <;> decide)).symm

theorem lastTwoHom_eq_pick : lastTwoHom.{u₀} = pick (Fin.succ : Fin 2 → Fin 3) := by
  refine Subtype.ext (funext fun i => ?_)
  fin_cases i
  · exact (pickComponent_eq_inl (σ := (Fin.succ : Fin 2 → Fin 3)) (i := (0 : Fin 3))
      (fun j => Fin.succ_ne_zero j)).symm
  · exact (pickComponent_apply (Fin.succ_injective 2) 0).symm
  · exact (pickComponent_apply (Fin.succ_injective 2) 1).symm

theorem dropPlaneHom_eq_pick : dropPlaneHom.{u₀} = pick (Fin.elim0 : Fin 0 → Fin 1) :=
  Subtype.ext (funext fun i =>
    (pickComponent_eq_inl (σ := (Fin.elim0 : Fin 0 → Fin 1)) (i := i) fun j => j.elim0).symm)

namespace HalfPlane

open PrTensor PrTensor.PrOp.Fam

variable {k : Type w} [CommRing k] {A : Pr.{w, w, w+1} k} [MonoidalCategory A.carrier]
  [BraidedCategory A.carrier] [BalancedBraided A.carrier]
  {σ : DiscCocone k A.carrier A.carrier orientation} {ψ : σ.oneDisc whole ≅ 𝟭 A.carrier}

/-- Readings given by one operation at equal morphisms agree when at most one source is kept. -/
theorem IsNumRead.agrees_of_subsingleton {m s : ℕ} [Subsingleton (Fin s)]
    {d : DiscEmbeddings orientation s} {Φ : (Fin s → A.carrier) → (Fin 1 → A.carrier)}
    {op : ∀ X : Fin s → A.carrier, σ.value.obj d X ⟶ σ.value.obj whole (Φ X)} {f f' : Mor m 1}
    {L L' : (Fin m → A.carrier) ⥤ (Fin 1 → A.carrier)}
    {a : (Val σ m 1).obj ⟨f⟩ ≅ L} {a' : (Val σ m 1).obj ⟨f'⟩ ≅ L'}
    {ν : Fin s ≃ Fibre f.index 0} {ν' : Fin s ≃ Fibre f'.index 0}
    (ha : IsNumRead (ψ := ψ) a op ν) (ha' : IsNumRead (ψ := ψ) a' op ν') (h : f = f') :
    Agrees a a' :=
  fun x => ha.agree_of_subsingleton ha' h x

/-- Readings given by one operation with two sources at equal morphisms agree when the first
sources do. -/
theorem IsNumRead.agrees_two {m : ℕ}
    {d : DiscEmbeddings orientation 2} {Φ : (Fin 2 → A.carrier) → (Fin 1 → A.carrier)}
    {op : ∀ X : Fin 2 → A.carrier, σ.value.obj d X ⟶ σ.value.obj whole (Φ X)} {f f' : Mor m 1}
    {L L' : (Fin m → A.carrier) ⥤ (Fin 1 → A.carrier)}
    {a : (Val σ m 1).obj ⟨f⟩ ≅ L} {a' : (Val σ m 1).obj ⟨f'⟩ ≅ L'}
    {ν : Fin 2 ≃ Fibre f.index 0} {ν' : Fin 2 ≃ Fibre f'.index 0}
    (ha : IsNumRead (ψ := ψ) a op ν) (ha' : IsNumRead (ψ := ψ) a' op ν') (h : f = f')
    (h₀ : (ν 0).1 = (ν' 0).1) : Agrees a a' :=
  fun x => ha.agree_two ha' h h₀ x

namespace ValComparison

variable (V : ValComparison σ ψ) {l m n p s : ℕ} {d : DiscEmbeddings orientation s}
  {Φ : (Fin s → A.carrier) → (Fin 1 → A.carrier)}
  {op : ∀ X : Fin s → A.carrier, σ.value.obj d X ⟶ σ.value.obj whole (Φ X)}

/-- A composite of casts of readings is given by the operation of the composite. -/
theorem exists_isNumRead_planesComp {φ : planes.{w + 1} m ⟶ planes.{w + 1} n}
    {χ : planes.{w + 1} n ⟶ planes.{w + 1} 1} {f : Mor m n} {g : Mor n 1}
    (hf : planesMor φ = f) (hg : planesMor χ = g)
    {L : (Fin m → A.carrier) ⥤ (Fin n → A.carrier)}
    {M : (Fin n → A.carrier) ⥤ (Fin 1 → A.carrier)}
    {a : (Val σ m n).obj ⟨f⟩ ≅ L} {b : (Val σ n 1).obj ⟨g⟩ ≅ M}
    {ν : Fin s ≃ Fibre (f.comp g).index 0} (h : IsNumRead (ψ := ψ) (V.readComp a b) op ν) :
    ∃ ν' : Fin s ≃ Fibre (planesMor (φ ≫ χ)).index 0, (∀ i, (ν' i).1 = (ν i).1) ∧
      IsNumRead (ψ := ψ) (V.planesComp (castRead hf a) (castRead hg b) (rfl : φ ≫ χ = _)) op ν' :=
  h.congr ((planesMor_comp φ χ).trans (congrArg₂ Mor.comp hf hg)) _
    (fun x => (V.agrees_planesComp hf hg a b x).1) fun x => (V.agrees_planesComp hf hg a b x).2

/-- Two readings composed and followed by a third are given by the operation of the composite. -/
theorem exists_isNumRead_planesComp_pair {φ : planes.{w + 1} l ⟶ planes.{w + 1} m}
    {χ : planes.{w + 1} m ⟶ planes.{w + 1} n} {θ : planes.{w + 1} l ⟶ planes.{w + 1} n}
    {π : planes.{w + 1} n ⟶ planes.{w + 1} 1} {f : Mor l m} {g : Mor m n} {h : Mor n 1}
    (hf : planesMor φ = f) (hg : planesMor χ = g) (hh : planesMor π = h)
    {L : (Fin l → A.carrier) ⥤ (Fin m → A.carrier)}
    {M : (Fin m → A.carrier) ⥤ (Fin n → A.carrier)}
    {N : (Fin n → A.carrier) ⥤ (Fin 1 → A.carrier)}
    {a : (Val σ l m).obj ⟨f⟩ ≅ L} {b : (Val σ m n).obj ⟨g⟩ ≅ M} {c : (Val σ n 1).obj ⟨h⟩ ≅ N}
    (e : φ ≫ χ = θ) {ν : Fin s ≃ Fibre (f.comp (g.comp h)).index 0}
    (hn : IsNumRead (ψ := ψ) (V.readComp a (V.readComp b c)) op ν) :
    ∃ ν' : Fin s ≃ Fibre (planesMor (θ ≫ π)).index 0, (∀ i, (ν' i).1 = (ν i).1) ∧
      IsNumRead (ψ := ψ) (V.planesComp (V.planesComp (castRead hf a) (castRead hg b) e)
        (castRead hh c) (rfl : θ ≫ π = _)) op ν' :=
  hn.congr (by rw [← e, planesMor_comp, planesMor_comp, hf, hg, hh, Mor.comp_assoc]) _
    (fun x => (V.agrees_planesComp_pair hf hg hh a b c e x).1)
    fun x => (V.agrees_planesComp_pair hf hg hh a b c e x).2

/-- Three readings composed and followed by a fourth are given by the operation of the
composite. -/
theorem exists_isNumRead_planesComp_triple {φ : planes.{w + 1} l ⟶ planes.{w + 1} m}
    {χ : planes.{w + 1} m ⟶ planes.{w + 1} n} {ξ : planes.{w + 1} n ⟶ planes.{w + 1} p}
    {θ : planes.{w + 1} l ⟶ planes.{w + 1} p}
    {π : planes.{w + 1} p ⟶ planes.{w + 1} 1} {f : Mor l m} {g : Mor m n} {h : Mor n p}
    {i : Mor p 1} (hf : planesMor φ = f) (hg : planesMor χ = g) (hh : planesMor ξ = h)
    (hi : planesMor π = i) {L : (Fin l → A.carrier) ⥤ (Fin m → A.carrier)}
    {M : (Fin m → A.carrier) ⥤ (Fin n → A.carrier)}
    {N : (Fin n → A.carrier) ⥤ (Fin p → A.carrier)}
    {O : (Fin p → A.carrier) ⥤ (Fin 1 → A.carrier)}
    {a : (Val σ l m).obj ⟨f⟩ ≅ L} {b : (Val σ m n).obj ⟨g⟩ ≅ M} {c : (Val σ n p).obj ⟨h⟩ ≅ N}
    {o : (Val σ p 1).obj ⟨i⟩ ≅ O} (e : φ ≫ χ ≫ ξ = θ)
    {ν : Fin s ≃ Fibre (f.comp (g.comp (h.comp i))).index 0}
    (hn : IsNumRead (ψ := ψ) (V.readComp a (V.readComp b (V.readComp c o))) op ν) :
    ∃ ν' : Fin s ≃ Fibre (planesMor (θ ≫ π)).index 0, (∀ j, (ν' j).1 = (ν j).1) ∧
      IsNumRead (ψ := ψ) (V.planesComp (V.planesComp (castRead hf a)
        (V.planesComp (castRead hg b) (castRead hh c) rfl) e) (castRead hi o)
        (rfl : θ ≫ π = _)) op ν' :=
  hn.congr (by
    rw [← e, planesMor_comp, planesMor_comp, planesMor_comp, hf, hg, hh, hi, Mor.comp_assoc,
      Mor.comp_assoc]) _
    (fun x => (V.agrees_planesComp_triple hf hg hh hi a b c o e x).1)
    fun x => (V.agrees_planesComp_triple hf hg hh hi a b c o e x).2

/-- The identification of the identity is given by the identity at the whole disc. -/
theorem exists_isNumRead_unit :
    ∃ ν : Fin 1 ≃ Fibre (planesMor (𝟙 (planes.{w + 1} 1))).index 0,
      IsNumRead (ψ := ψ) (castRead (planesMor_id.{w + 1} 1) (idAt σ ψ 1)) (idOp σ) ν := by
  have h : IsNumRead (ψ := ψ) (idAt σ ψ 1) (idOp σ) (totalNumbering isTotal_id) := by
    refine ⟨topDiscs_id, fun x => ⟨rfl, ?_⟩⟩
    rw [idAt_top]
    have key : ∀ {e : DiscEmbeddings orientation 1} (he : e = whole) (X : Fin 1 → A.carrier)
        {Z : A.carrier} (u : Z ⟶ σ.value.obj e X),
        HEq (u ≫ (σ.value.cast he (eq_update_zero X)).hom ≫ ψ.hom.app _)
          (u ≫ (σ.value.cast he rfl).hom ≫ idOp σ X ≫
            (σ.value.cast rfl (eq_update_zero _)).hom ≫ ψ.hom.app _) := by
      intro e he X Z u
      subst he
      refine heq_of_eq (congrArg (u ≫ ·) ?_)
      simp [DiscValue.cast]
    exact key topDiscs_id x _
  obtain ⟨ν, -, hν⟩ := h.castRead (planesMor_id.{w + 1} 1)
  exact ⟨ν, hν⟩

/-- A selection followed by a projection is a projection. -/
theorem sameCell_select {φ : planes.{w + 1} m ⟶ planes.{w + 1} n} (q : Fin m → Option (Fin n))
    (h : Mor.IsInert q) (hφ : planesMor φ = Mor.inert q h)
    {R : planesPower A m ⟶ planesPower A n} (hR : PrOp.Fam.Hom.index R = Fam.Hom.index φ)
    (hL : inertLabel (A := A.carrier) q h = PrOp.Fam.Hom.functor R) (j : Fin n) (i : Fin m)
    (e : φ ≫ inertHom (planes.{w + 1} n) j = inertHom (planes.{w + 1} m) i) :
    V.planesPseudo.SameCell
      (V.planesPseudo.composite (V.cellOf hR (pickRead σ ψ q h hφ) hL) (V.planesPick n j))
      (V.planesPick m i) := by
  obtain ⟨ν, hν⟩ := isNumRead_inertAt σ ψ _ (isInert_projIndex j)
  obtain ⟨ν', -, hν'⟩ := V.exists_isNumRead_planesComp hφ (planesMor_inertHom j)
    (V.isNumRead_inert _ h hν)
  obtain ⟨μ, hμ⟩ := isNumRead_inertAt σ ψ _ (isInert_projIndex i)
  obtain ⟨μ', -, hμ'⟩ := hμ.castRead (planesMor_inertHom i)
  exact V.sameCell_composite_cellOf e
    (hν'.agrees_of_subsingleton hμ' (congrArg planesMor e))

theorem first_zero :
    V.planesPseudo.SameCell (V.planesPseudo.composite V.firstCell (V.planesPick 2 0))
      (V.planesPick 3 0) :=
  V.sameCell_select _ _ _ _ _ (0 : Fin 2) (0 : Fin 3) (by
    rw [inertHom_eq_planeProj, inertHom_eq_planeProj, firstTwoHom_eq_pick]
    exact pick_comp _ _ (firstTwo_injective 1) (Function.injective_of_subsingleton _))

theorem first_one :
    V.planesPseudo.SameCell (V.planesPseudo.composite V.firstCell (V.planesPick 2 1))
      (V.planesPick 3 1) :=
  V.sameCell_select _ _ _ _ _ (1 : Fin 2) (1 : Fin 3) (by
    rw [inertHom_eq_planeProj, inertHom_eq_planeProj, firstTwoHom_eq_pick]
    exact pick_comp _ _ (firstTwo_injective 1) (Function.injective_of_subsingleton _))

theorem last_zero :
    V.planesPseudo.SameCell (V.planesPseudo.composite V.lastCell (V.planesPick 2 0))
      (V.planesPick 3 1) :=
  V.sameCell_select _ _ _ _ _ (0 : Fin 2) (1 : Fin 3) (by
    rw [inertHom_eq_planeProj, inertHom_eq_planeProj, lastTwoHom_eq_pick]
    exact pick_comp _ _ (Fin.succ_injective 2) (Function.injective_of_subsingleton _))

theorem last_one :
    V.planesPseudo.SameCell (V.planesPseudo.composite V.lastCell (V.planesPick 2 1))
      (V.planesPick 3 2) :=
  V.sameCell_select _ _ _ _ _ (1 : Fin 2) (2 : Fin 3) (by
    rw [inertHom_eq_planeProj, inertHom_eq_planeProj, lastTwoHom_eq_pick]
    exact pick_comp _ _ (Fin.succ_injective 2) (Function.injective_of_subsingleton _))

/-- The first plane after splitting the first, and the splitting of the first two planes. -/
theorem agrees_pair_first {φ : planes.{w + 1} 3 ⟶ planes.{w + 1} 2}
    {χ : planes.{w + 1} 2 ⟶ planes.{w + 1} 1} {φ' : planes.{w + 1} 3 ⟶ planes.{w + 1} 2}
    {χ' : planes.{w + 1} 2 ⟶ planes.{w + 1} 1} (hf : planesMor φ = pairMor 1)
    {q : Fin 2 → Option (Fin 1)} {hq : Mor.IsInert q} (hg : planesMor χ = Mor.inert q hq)
    (h₀ : q 0 = some 0) (h₁ : q 1 = none) {q' : Fin 3 → Option (Fin 2)} {hq' : Mor.IsInert q'}
    (hf' : planesMor φ' = Mor.inert q' hq') (h₀' : q' 0 = some 0)
    (hg' : planesMor χ' = pairMor 0) (e : φ ≫ χ = φ' ≫ χ') :
    Agrees (V.planesComp (castRead hf (mergeAt σ ψ 1)) (castRead hg (inertAt σ ψ q hq))
        (rfl : φ ≫ χ = _))
      (V.planesComp (castRead hf' (inertAt σ ψ q' hq')) (castRead hg' (mergeAt σ ψ 0))
        (rfl : φ' ≫ χ' = _)) := by
  obtain ⟨ν, hν⟩ := isNumRead_inertAt σ ψ q hq
  have : IsEmpty {j : Fin 1 // (Mor.inert q hq).index j.succ = some 0} :=
    ⟨fun ⟨j, hj⟩ => by
      obtain rfl := Subsingleton.elim j 0
      exact Option.some_ne_none _ (hj.symm.trans h₁)⟩
  obtain ⟨ν', hv, hν'⟩ := V.exists_isNumRead_planesComp hf hg
    (V.isNumRead_pair_first (r := 1) h₀ (Equiv.equivOfIsEmpty _ _) hν)
  obtain ⟨μ', hw, hμ'⟩ := V.exists_isNumRead_planesComp hf' hg'
    (V.isNumRead_inert q' hq' (isNumRead_mergeAt σ ψ))
  exact hν'.agrees_two hμ' (congrArg planesMor e)
    ((hv 0).trans ((hw 0).trans (source_eq q' hq' (a := (0 : Fin 3)) h₀')).symm)

/-- The other plane after splitting the first is kept. -/
theorem agrees_pair_succ {φ : planes.{w + 1} 3 ⟶ planes.{w + 1} 2}
    {χ : planes.{w + 1} 2 ⟶ planes.{w + 1} 1} {θ : planes.{w + 1} 3 ⟶ planes.{w + 1} 1}
    (hf : planesMor φ = pairMor 1) {q : Fin 2 → Option (Fin 1)} {hq : Mor.IsInert q}
    (hg : planesMor χ = Mor.inert q hq) (h₀ : q 0 = none) {q' : Fin 3 → Option (Fin 1)}
    {hq' : Mor.IsInert q'} (hθ : planesMor θ = Mor.inert q' hq') (e : φ ≫ χ = θ) :
    Agrees (V.planesComp (castRead hf (mergeAt σ ψ 1)) (castRead hg (inertAt σ ψ q hq))
        (rfl : φ ≫ χ = _))
      (castRead hθ (inertAt σ ψ q' hq')) := by
  obtain ⟨ν, hν⟩ := isNumRead_inertAt σ ψ q hq
  obtain ⟨ν', -, hν'⟩ := V.exists_isNumRead_planesComp hf hg
    (V.isNumRead_pair_succ (r := 1)
      (fun h => Option.some_ne_none _ (h.symm.trans h₀)) hν)
  obtain ⟨μ, hμ⟩ := isNumRead_inertAt σ ψ q' hq'
  obtain ⟨μ', -, hμ'⟩ := hμ.castRead hθ
  exact hν'.agrees_of_subsingleton hμ' (congrArg planesMor e)

/-- The first plane after the multiplication of the last two is kept. -/
theorem agrees_rotate_first {φ : planes.{w + 1} 3 ⟶ planes.{w + 1} 3}
    {χ : planes.{w + 1} 3 ⟶ planes.{w + 1} 2} {ξ : planes.{w + 1} 2 ⟶ planes.{w + 1} 2}
    {π : planes.{w + 1} 2 ⟶ planes.{w + 1} 1} {θ : planes.{w + 1} 3 ⟶ planes.{w + 1} 1}
    (hf : planesMor φ = relabelMor (rotateThree 0)) (hg : planesMor χ = pairMor 1)
    (hh : planesMor ξ = relabelMor (swapFirst 0)) {q : Fin 2 → Option (Fin 1)}
    {hq : Mor.IsInert q} (hi : planesMor π = Mor.inert q hq) (h₁ : q 1 = none)
    {q' : Fin 3 → Option (Fin 1)} {hq' : Mor.IsInert q'} (hθ : planesMor θ = Mor.inert q' hq')
    (e : (φ ≫ χ ≫ ξ) ≫ π = θ) :
    Agrees (V.planesComp (V.planesComp (castRead hf (relabelAtMor σ ψ (rotateThree 0)))
          (V.planesComp (castRead hg (mergeAt σ ψ 1))
            (castRead hh (relabelAtMor σ ψ (swapFirst 0))) rfl) rfl)
        (castRead hi (inertAt σ ψ q hq)) (rfl : (φ ≫ χ ≫ ξ) ≫ π = _))
      (castRead hθ (inertAt σ ψ q' hq')) := by
  obtain ⟨ν, hν⟩ := isNumRead_inertAt σ ψ q hq
  obtain ⟨ν', -, hν'⟩ := V.exists_isNumRead_planesComp_triple hf hg hh hi rfl
    (V.isNumRead_inert _ (Mor.isInert_equiv (rotateThree 0))
      (V.isNumRead_pair_succ (r := 1) (fun h => Option.some_ne_none _ (h.symm.trans h₁))
        (V.isNumRead_inert _ (Mor.isInert_equiv (swapFirst 0)) hν)))
  obtain ⟨μ, hμ⟩ := isNumRead_inertAt σ ψ q' hq'
  obtain ⟨μ', -, hμ'⟩ := hμ.castRead hθ
  exact hν'.agrees_of_subsingleton hμ' (congrArg planesMor e)

/-- The last plane after the multiplication of the last two, and the splitting of those two. -/
theorem agrees_rotate_last {φ : planes.{w + 1} 3 ⟶ planes.{w + 1} 3}
    {χ : planes.{w + 1} 3 ⟶ planes.{w + 1} 2} {ξ : planes.{w + 1} 2 ⟶ planes.{w + 1} 2}
    {π : planes.{w + 1} 2 ⟶ planes.{w + 1} 1} {φ' : planes.{w + 1} 3 ⟶ planes.{w + 1} 2}
    {χ' : planes.{w + 1} 2 ⟶ planes.{w + 1} 1}
    (hf : planesMor φ = relabelMor (rotateThree 0)) (hg : planesMor χ = pairMor 1)
    (hh : planesMor ξ = relabelMor (swapFirst 0)) {q : Fin 2 → Option (Fin 1)}
    {hq : Mor.IsInert q} (hi : planesMor π = Mor.inert q hq) (h₀ : q 0 = none)
    (h₁ : q 1 = some 0) {q' : Fin 3 → Option (Fin 2)} {hq' : Mor.IsInert q'}
    (hf' : planesMor φ' = Mor.inert q' hq') (h₁' : q' 1 = some 0)
    (hg' : planesMor χ' = pairMor 0) (e : (φ ≫ χ ≫ ξ) ≫ π = φ' ≫ χ') :
    Agrees (V.planesComp (V.planesComp (castRead hf (relabelAtMor σ ψ (rotateThree 0)))
          (V.planesComp (castRead hg (mergeAt σ ψ 1))
            (castRead hh (relabelAtMor σ ψ (swapFirst 0))) rfl) rfl)
        (castRead hi (inertAt σ ψ q hq)) (rfl : (φ ≫ χ ≫ ξ) ≫ π = _))
      (V.planesComp (castRead hf' (inertAt σ ψ q' hq')) (castRead hg' (mergeAt σ ψ 0))
        (rfl : φ' ≫ χ' = _)) := by
  obtain ⟨ν, hν⟩ := isNumRead_inertAt σ ψ q hq
  have : IsEmpty {j : Fin 1 //
      ((relabelMor (swapFirst 0)).comp (Mor.inert q hq)).index j.succ = some 0} :=
    ⟨fun ⟨j, hj⟩ => by
      obtain rfl := Subsingleton.elim j 0
      exact Option.some_ne_none _ (hj.symm.trans h₀)⟩
  obtain ⟨ν', hv, hν'⟩ := V.exists_isNumRead_planesComp_triple hf hg hh hi rfl
    (V.isNumRead_inert _ (Mor.isInert_equiv (rotateThree 0))
      (V.isNumRead_pair_first (r := 1) (h₁ :) (Equiv.equivOfIsEmpty _ _)
        (V.isNumRead_inert _ (Mor.isInert_equiv (swapFirst 0)) hν)))
  obtain ⟨μ', hw, hμ'⟩ := V.exists_isNumRead_planesComp hf' hg'
    (V.isNumRead_inert q' hq' (isNumRead_mergeAt σ ψ))
  exact hν'.agrees_two hμ' (congrArg planesMor e)
    (((hv 0).trans (source_eq _ _ (a := (1 : Fin 3)) rfl)).trans
      ((hw 0).trans (source_eq q' hq' (a := (1 : Fin 3)) h₁')).symm)

/-- The first plane after forgetting the first, and the forgetting of none. -/
theorem agrees_drop_first {φ : planes.{w + 1} 1 ⟶ planes.{w + 1} 2}
    {χ : planes.{w + 1} 2 ⟶ planes.{w + 1} 1} {φ' : planes.{w + 1} 1 ⟶ planes.{w + 1} 0}
    {χ' : planes.{w + 1} 0 ⟶ planes.{w + 1} 1} (hf : planesMor φ = dropMor 1)
    {q : Fin 2 → Option (Fin 1)} {hq : Mor.IsInert q} (hg : planesMor χ = Mor.inert q hq)
    (h₀ : q 0 = some 0) (h₁ : q 1 = none) {q' : Fin 1 → Option (Fin 0)} {hq' : Mor.IsInert q'}
    (hf' : planesMor φ' = Mor.inert q' hq') (hg' : planesMor χ' = dropMor 0)
    (e : φ ≫ χ = φ' ≫ χ') :
    Agrees (V.planesComp (castRead hf (dropAt σ ψ 1)) (castRead hg (inertAt σ ψ q hq))
        (rfl : φ ≫ χ = _))
      (V.planesComp (castRead hf' (inertAt σ ψ q' hq')) (castRead hg' (dropAt σ ψ 0))
        (rfl : φ' ≫ χ' = _)) := by
  obtain ⟨ν, hν⟩ := isNumRead_inertAt σ ψ q hq
  have : IsEmpty {j : Fin 1 // (Mor.inert q hq).index j.succ = some 0} :=
    ⟨fun ⟨j, hj⟩ => by
      obtain rfl := Subsingleton.elim j 0
      exact Option.some_ne_none _ (hj.symm.trans h₁)⟩
  obtain ⟨ν', -, hν'⟩ := V.exists_isNumRead_planesComp hf hg
    (V.isNumRead_drop_first (r := 1) h₀ (Equiv.equivOfIsEmpty _ _) hν)
  obtain ⟨μ', -, hμ'⟩ := V.exists_isNumRead_planesComp hf' hg'
    (V.isNumRead_inert q' hq' (isNumRead_dropAt σ ψ))
  exact hν'.agrees_of_subsingleton hμ' (congrArg planesMor e)

/-- The other plane after forgetting the first is kept. -/
theorem agrees_drop_succ {φ : planes.{w + 1} 1 ⟶ planes.{w + 1} 2}
    {χ : planes.{w + 1} 2 ⟶ planes.{w + 1} 1} (hf : planesMor φ = dropMor 1)
    {q : Fin 2 → Option (Fin 1)} {hq : Mor.IsInert q} (hg : planesMor χ = Mor.inert q hq)
    (h₀ : q 0 = none) (e : φ ≫ χ = 𝟙 _) :
    Agrees (V.planesComp (castRead hf (dropAt σ ψ 1)) (castRead hg (inertAt σ ψ q hq))
        (rfl : φ ≫ χ = _))
      (castRead (planesMor_id.{w + 1} 1) (idAt σ ψ 1)) := by
  obtain ⟨ν, hν⟩ := isNumRead_inertAt σ ψ q hq
  obtain ⟨ν', -, hν'⟩ := V.exists_isNumRead_planesComp hf hg
    (V.isNumRead_drop_succ (r := 1)
      (fun h => Option.some_ne_none _ (h.symm.trans h₀)) hν)
  obtain ⟨μ', hμ'⟩ := exists_isNumRead_unit (σ := σ) (ψ := ψ)
  exact hν'.agrees_of_subsingleton hμ' (congrArg planesMor e)

/-- The first plane after forgetting the first and exchanging is the other. -/
theorem agrees_dropSwap_first {φ : planes.{w + 1} 1 ⟶ planes.{w + 1} 2}
    {ξ : planes.{w + 1} 2 ⟶ planes.{w + 1} 2} {θ : planes.{w + 1} 1 ⟶ planes.{w + 1} 2}
    {π : planes.{w + 1} 2 ⟶ planes.{w + 1} 1} (hf : planesMor φ = dropMor 1)
    (hh : planesMor ξ = relabelMor (swapFirst 0)) (eθ : φ ≫ ξ = θ)
    {q : Fin 2 → Option (Fin 1)} {hq : Mor.IsInert q} (hi : planesMor π = Mor.inert q hq)
    (h₁ : q 1 = none) (e : θ ≫ π = 𝟙 _) :
    Agrees (V.planesComp (V.planesComp (castRead hf (dropAt σ ψ 1))
          (castRead hh (relabelAtMor σ ψ (swapFirst 0))) eθ)
        (castRead hi (inertAt σ ψ q hq)) (rfl : θ ≫ π = _))
      (castRead (planesMor_id.{w + 1} 1) (idAt σ ψ 1)) := by
  obtain ⟨ν, hν⟩ := isNumRead_inertAt σ ψ q hq
  obtain ⟨ν', -, hν'⟩ := V.exists_isNumRead_planesComp_pair hf hh hi eθ
    (V.isNumRead_drop_succ (r := 1) (fun h => Option.some_ne_none _ (h.symm.trans h₁))
      (V.isNumRead_inert _ (Mor.isInert_equiv (swapFirst 0)) hν))
  obtain ⟨μ', hμ'⟩ := exists_isNumRead_unit (σ := σ) (ψ := ψ)
  exact hν'.agrees_of_subsingleton hμ' (congrArg planesMor e)

/-- The other plane after forgetting the first and exchanging, and the forgetting of none. -/
theorem agrees_dropSwap_last {φ : planes.{w + 1} 1 ⟶ planes.{w + 1} 2}
    {ξ : planes.{w + 1} 2 ⟶ planes.{w + 1} 2} {θ : planes.{w + 1} 1 ⟶ planes.{w + 1} 2}
    {π : planes.{w + 1} 2 ⟶ planes.{w + 1} 1} {φ' : planes.{w + 1} 1 ⟶ planes.{w + 1} 0}
    {χ' : planes.{w + 1} 0 ⟶ planes.{w + 1} 1} (hf : planesMor φ = dropMor 1)
    (hh : planesMor ξ = relabelMor (swapFirst 0)) (eθ : φ ≫ ξ = θ)
    {q : Fin 2 → Option (Fin 1)} {hq : Mor.IsInert q} (hi : planesMor π = Mor.inert q hq)
    (h₀ : q 0 = none) (h₁ : q 1 = some 0) {q' : Fin 1 → Option (Fin 0)} {hq' : Mor.IsInert q'}
    (hf' : planesMor φ' = Mor.inert q' hq') (hg' : planesMor χ' = dropMor 0)
    (e : θ ≫ π = φ' ≫ χ') :
    Agrees (V.planesComp (V.planesComp (castRead hf (dropAt σ ψ 1))
          (castRead hh (relabelAtMor σ ψ (swapFirst 0))) eθ)
        (castRead hi (inertAt σ ψ q hq)) (rfl : θ ≫ π = _))
      (V.planesComp (castRead hf' (inertAt σ ψ q' hq')) (castRead hg' (dropAt σ ψ 0))
        (rfl : φ' ≫ χ' = _)) := by
  obtain ⟨ν, hν⟩ := isNumRead_inertAt σ ψ q hq
  have : IsEmpty {j : Fin 1 //
      ((relabelMor (swapFirst 0)).comp (Mor.inert q hq)).index j.succ = some 0} :=
    ⟨fun ⟨j, hj⟩ => by
      obtain rfl := Subsingleton.elim j 0
      exact Option.some_ne_none _ (hj.symm.trans h₀)⟩
  obtain ⟨ν', -, hν'⟩ := V.exists_isNumRead_planesComp_pair hf hh hi eθ
    (V.isNumRead_drop_first (r := 1) (h₁ :) (Equiv.equivOfIsEmpty _ _)
      (V.isNumRead_inert _ (Mor.isInert_equiv (swapFirst 0)) hν))
  obtain ⟨μ', -, hμ'⟩ := V.exists_isNumRead_planesComp hf' hg'
    (V.isNumRead_inert q' hq' (isNumRead_dropAt σ ψ))
  exact hν'.agrees_of_subsingleton hμ' (congrArg planesMor e)

variable (hA : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier)))

theorem mulLeft_zero :
    V.planesPseudo.SameCell (V.planesPseudo.composite (V.mulLeftCell hA) (V.planesPick 2 0))
      (V.planesPseudo.composite V.firstCell (V.mulCell hA)) := by
  have hP : ∀ t, mulLeftBack.{w + 1} t ≫ inertHom (planes.{w + 1} 2) (0 : Fin 2) =
      firstTwoHom ≫ pairBack t := fun t => by
    rw [inertHom_eq_planeProj, firstTwoHom_eq_pick]
    exact besideEmbedding_comp_planeProj_zero _
  have e := hP 0
  have e₀ := hP 1
  rw [Path.source, Path.source] at e
  rw [Path.target, Path.target] at e₀
  refine V.sameCell_composite_composite e ?_
  rw [mulLeftRead_eq, mulRead_eq, V.planesComp_moveRead_left, V.planesComp_moveRead_right]
  exact Agrees.moveRead _ _ (fun t => congrArg planesMor (hP t))
    (V.agrees_pair_first _ (planesMor_inertHom (0 : Fin 2)) rfl rfl
      (planesMor_selectHom _ (isInert_twoIndex (by decide)) _ _) rfl _ e₀)

theorem mulLeft_one :
    V.planesPseudo.SameCell (V.planesPseudo.composite (V.mulLeftCell hA) (V.planesPick 2 1))
      (V.planesPick 3 2) := by
  have hP : ∀ t, mulLeftBack.{w + 1} t ≫ inertHom (planes.{w + 1} 2) (1 : Fin 2) =
      inertHom (planes.{w + 1} 3) (2 : Fin 3) := fun t => by
    rw [inertHom_eq_planeProj, inertHom_eq_planeProj]
    exact besideEmbedding_comp_planeProj_one _
  have e := hP 0
  have e₀ := hP 1
  rw [Path.source] at e
  rw [Path.target] at e₀
  refine V.sameCell_composite_cellOf e ?_
  rw [mulLeftRead_eq, V.planesComp_moveRead_left]
  refine (Agrees.moveRead _ (Path.refl _) (fun t => congrArg planesMor (hP t))
    (V.agrees_pair_succ _ (planesMor_inertHom (1 : Fin 2)) rfl
      (planesMor_inertHom (2 : Fin 3)) e₀)).trans ?_
  rw [moveRead_refl]
  exact fun _ => ⟨rfl, HEq.rfl⟩

theorem mulRight_zero :
    V.planesPseudo.SameCell (V.planesPseudo.composite (V.mulRightCell hA) (V.planesPick 2 0))
      (V.planesPick 3 0) := by
  have hP : ∀ t, mulRightBack.{w + 1} t ≫ inertHom (planes.{w + 1} 2) (0 : Fin 2) =
      inertHom (planes.{w + 1} 3) (0 : Fin 3) := fun t => by
    rw [inertHom_eq_planeProj, inertHom_eq_planeProj]
    exact besideRight_comp_planeProj_zero _
  have e := hP 0
  have e₀ := hP 1
  rw [Path.source] at e
  rw [Path.target] at e₀
  refine V.sameCell_composite_cellOf e ?_
  rw [V.mulRightRead_eq, V.planesComp_moveRead_left]
  refine (Agrees.moveRead _ (Path.refl _) (fun t => congrArg planesMor (hP t))
    (V.agrees_rotate_first _ _ _ (planesMor_inertHom (0 : Fin 2)) rfl
      (planesMor_inertHom (0 : Fin 3)) e₀)).trans ?_
  rw [moveRead_refl]
  exact fun _ => ⟨rfl, HEq.rfl⟩

theorem mulRightMap_comp_inertHom_one :
    mulRightMap.toHom.{w + 1} ≫ inertHom (planes.{w + 1} 2) (1 : Fin 2) =
      lastTwoHom ≫ mulMap.toHom := by
  have h := besideRight_comp_planeProj_one.{w + 1} (pairFamily 1)
  rwa [← inertHom_eq_planeProj, ← lastTwoHom_eq_pick, pairFamily_one, besideRight_mulMap] at h

/-- The last plane after the multiplication on the right, and the multiplication of the last two,
as readings. -/
theorem agrees_mulRight_one :
    Agrees (V.planesComp V.mulRightRead
        (pickRead σ ψ (projIndex (1 : Fin 2)) (isInert_projIndex _) (planesMor_inertHom _))
        (rfl : mulRightMap.toHom.{w + 1} ≫ inertHom (planes.{w + 1} 2) (1 : Fin 2) = _))
      (V.planesComp (lastRead σ ψ) (mulRead σ ψ)
        (rfl : lastTwoHom.{w} ≫ mulMap.toHom = _)) := by
  have hP : ∀ t, mulRightBack.{w + 1} t ≫ inertHom (planes.{w + 1} 2) (1 : Fin 2) =
      lastTwoHom ≫ pairBack t := fun t => by
    rw [inertHom_eq_planeProj, lastTwoHom_eq_pick]
    exact besideRight_comp_planeProj_one _
  have e₀ := hP 1
  rw [Path.target, Path.target] at e₀
  rw [V.mulRightRead_eq, mulRead_eq, V.planesComp_moveRead_left, V.planesComp_moveRead_right]
  exact Agrees.moveRead _ _ (fun t => congrArg planesMor (hP t))
    (V.agrees_rotate_last _ _ _ (planesMor_inertHom (1 : Fin 2)) rfl rfl
      (planesMor_selectHom _ (isInert_twoIndex (by decide)) _ _) rfl _ e₀)

theorem mulRight_one :
    V.planesPseudo.SameCell (V.planesPseudo.composite (V.mulRightCell hA) (V.planesPick 2 1))
      (V.planesPseudo.composite V.lastCell (V.mulCell hA)) :=
  V.sameCell_composite_composite mulRightMap_comp_inertHom_one V.agrees_mulRight_one

theorem unitLeft_zero :
    V.planesPseudo.SameCell (V.planesPseudo.composite V.unitLeftCell (V.planesPick 2 0))
      (V.planesPseudo.composite V.dropCell' V.emptyCell) := by
  have e : unitLeftMap.toHom.{w + 1} ≫ inertHom (planes.{w + 1} 2) (0 : Fin 2) =
      dropPlaneHom ≫ unitMap.toHom := by
    rw [inertHom_eq_planeProj, dropPlaneHom_eq_pick]
    exact unitLeftMap_comp_planeProj_zero
  refine V.sameCell_composite_composite e ?_
  rw [unitLeftRead_eq, unitRead_eq]
  exact V.agrees_drop_first _ (planesMor_inertHom (0 : Fin 2)) rfl rfl
    (planesMor_selectHom _ isInert_none _ _) _ e

theorem unitLeft_one :
    V.planesPseudo.SameCell (V.planesPseudo.composite V.unitLeftCell (V.planesPick 2 1))
      (V.planesPseudo.unit 1) := by
  have e : unitLeftMap.toHom.{w + 1} ≫ inertHom (planes.{w + 1} 2) (1 : Fin 2) = 𝟙 _ := by
    rw [inertHom_eq_planeProj]
    exact unitLeftMap_comp_planeProj_one.trans planeProj_zero
  refine V.sameCell_composite_unit e ?_
  rw [unitLeftRead_eq]
  exact V.agrees_drop_succ _ (planesMor_inertHom (1 : Fin 2)) rfl e

theorem unitRight_zero :
    V.planesPseudo.SameCell (V.planesPseudo.composite V.unitRightCell (V.planesPick 2 0))
      (V.planesPseudo.unit 1) := by
  have e : unitRightMap.toHom.{w + 1} ≫ inertHom (planes.{w + 1} 2) (0 : Fin 2) = 𝟙 _ := by
    rw [inertHom_eq_planeProj]
    exact unitRightMap_comp_planeProj_zero.trans planeProj_zero
  refine V.sameCell_composite_unit e ?_
  rw [V.unitRightRead_eq]
  exact V.agrees_dropSwap_first _ _ _ (planesMor_inertHom (0 : Fin 2)) rfl e

theorem unitRight_one :
    V.planesPseudo.SameCell (V.planesPseudo.composite V.unitRightCell (V.planesPick 2 1))
      (V.planesPseudo.composite V.dropCell' V.emptyCell) := by
  have e : unitRightMap.toHom.{w + 1} ≫ inertHom (planes.{w + 1} 2) (1 : Fin 2) =
      dropPlaneHom ≫ unitMap.toHom := by
    rw [inertHom_eq_planeProj, dropPlaneHom_eq_pick]
    exact unitRightMap_comp_planeProj_one
  refine V.sameCell_composite_composite e ?_
  rw [V.unitRightRead_eq, unitRead_eq]
  exact V.agrees_dropSwap_last _ _ _ (planesMor_inertHom (1 : Fin 2)) rfl rfl
    (planesMor_selectHom _ isInert_none _ _) _ e

/-- The exchange followed by a projection is the other projection. -/
theorem swap_comp (j i : Fin 2) (e₀ : (swapFirst 0).symm j = i) :
    V.planesPseudo.SameCell (V.planesPseudo.composite V.swapCell (V.planesPick 2 j))
      (V.planesPick 2 i) :=
  V.sameCell_select _ _ planesMor_swapMap _ _ j i (by
    rw [inertHom_eq_planeProj, inertHom_eq_planeProj, swapMap_toHom_eq]
    refine (congrArg (· ≫ _) (configHom_relabel (swapFirst 0))).trans ?_
    refine (pick_comp _ _ (Equiv.injective _) (Function.injective_of_subsingleton _)).trans ?_
    exact congrArg pick (funext fun _ => e₀))

end ValComparison

end HalfPlane

end FactorizationHomology.Bridge

end
