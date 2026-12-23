import Canon.HigherFusion.GappedBoundary.Proofs.Chains.ChainSegal
import Canon.HigherFusion.GappedBoundary.Proofs.Chains.LoopAssociative
import Canon.Lemmas.HigherFusion.GappedBoundary.MonoidalSquare
import Canon.Lemmas.FurtherNotions.LoopUnits.Interchange

/-!
# The category of endomorphisms of an identity exists

For an object `x` of a complete fold Segal space composition of loops along `x` and along the
identity of `x` are two compatible products on the homotopy category of loops, so they make it
the braided category of endomorphisms of the identity of `x`.

## Main results

* `HigherFusion.exists_loopComparisons`: a category of endomorphisms of the identity exists.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace
open Functor.LaxMonoidal

noncomputable section

namespace HigherFusion

section Transport

variable {B : Type*} [Category B] [MonoidalCategory B]

/-- A comparison at equal objects. -/
theorem comparison_congr {P : Type*} {F₂ F₀ F₁ : P → B} (η : ∀ T, F₂ T ⊗ F₀ T ⟶ F₁ T) {T T' : P}
    (hT : T = T') {a b c : B} (ha : a = F₂ T) (hb : b = F₀ T) (hc : F₁ T = c) (ha' : a = F₂ T')
    (hb' : b = F₀ T') (hc' : F₁ T' = c) :
    (eqToHom ha ⊗ₘ eqToHom hb) ≫ η T ≫ eqToHom hc =
      (eqToHom ha' ⊗ₘ eqToHom hb') ≫ η T' ≫ eqToHom hc' := by
  subst hT; rfl

/-- A comparison moved along identifications of its cells. -/
theorem conjugate_cell {p p' p₀ p₁ q q' q₀ q₁ r r' r₀ r₁ : B} (cp : p = p') (cq : q = q')
    (cr : r' = r) (mp : p₁ ≅ p) (mq : q₁ ≅ q) (mr : r₁ ≅ r) (np : p₀ ≅ p') (nq : q₀ ≅ q')
    (nr : r₀ ≅ r') (c : p₀ ⊗ q₀ ⟶ r₀) (ep : p₁ = p₀) (eq : q₁ = q₀) (er : r₁ = r₀)
    (hp : mp.hom ≫ eqToHom cp = eqToHom ep ≫ np.hom)
    (hq : mq.hom ≫ eqToHom cq = eqToHom eq ≫ nq.hom)
    (hr : mr.hom ≫ eqToHom cr.symm = eqToHom er ≫ nr.hom) :
    (eqToHom cp ⊗ₘ eqToHom cq) ≫ ((np.inv ⊗ₘ nq.inv) ≫ c ≫ nr.hom) ≫ eqToHom cr =
      (mp.inv ⊗ₘ mq.inv) ≫ ((eqToHom ep ⊗ₘ eqToHom eq) ≫ c ≫ eqToHom er.symm) ≫ mr.hom := by
  subst cp cq cr ep eq er
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hp hq hr
  obtain rfl : mp = np := Iso.ext hp
  obtain rfl : mq = nq := Iso.ext hq
  obtain rfl : mr = nr := Iso.ext hr
  simp

/-- A left unit law moved along equalities and an identification of the values. -/
theorem leftUnit_transport {N : B → B} (ν : ∀ z, z ≅ N z) {x w a b r M : B} (t : w ≅ 𝟙_ B)
    (η : a ⊗ b ⟶ r) (ea : a = w) (eb : b = x) (er : r = x)
    (hη : η ≫ eqToHom er = ((eqToHom ea ≫ t.hom) ⊗ₘ eqToHom eb) ≫ (λ_ x).hom)
    (p₁ : N w = M) (q₁ : M = N a) (p₂ : N x = N b) (p₃ : N r = N x) :
    (λ_ (N x)).hom = ((t.inv ≫ (ν w).hom) ≫ eqToHom p₁) ▷ N x ≫
      ((eqToHom q₁ ⊗ₘ eqToHom p₂) ≫ (((ν a).inv ⊗ₘ (ν b).inv) ≫ η ≫ (ν r).hom) ≫
        eqToHom p₃) := by
  subst ea eb er p₁
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp, id_tensorHom_id] at hη ⊢
  rw [hη]
  simp only [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.assoc,
    Category.comp_id, Category.id_comp]
  rw [Iso.hom_inv_id_assoc, Iso.inv_hom_id, id_tensorHom, leftUnitor_naturality_assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- A right unit law moved along equalities and an identification of the values. -/
theorem rightUnit_transport {N : B → B} (ν : ∀ z, z ≅ N z) {x w a b r M : B} (t : w ≅ 𝟙_ B)
    (η : a ⊗ b ⟶ r) (ea : a = x) (eb : b = w) (er : r = x)
    (hη : η ≫ eqToHom er = (eqToHom ea ⊗ₘ (eqToHom eb ≫ t.hom)) ≫ (ρ_ x).hom)
    (p₁ : N w = M) (q₁ : M = N b) (p₂ : N x = N a) (p₃ : N r = N x) :
    (ρ_ (N x)).hom = N x ◁ ((t.inv ≫ (ν w).hom) ≫ eqToHom p₁) ≫
      ((eqToHom p₂ ⊗ₘ eqToHom q₁) ≫ (((ν a).inv ⊗ₘ (ν b).inv) ≫ η ≫ (ν r).hom) ≫
        eqToHom p₃) := by
  subst ea eb er p₁
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp, id_tensorHom_id] at hη ⊢
  rw [hη]
  simp only [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.assoc,
    Category.comp_id, Category.id_comp]
  rw [Iso.hom_inv_id_assoc, Iso.inv_hom_id, tensorHom_id, rightUnitor_naturality_assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- An interchange moved along identifications of the cells. -/
theorem interchange_conjugate [BraidedCategory B]
    {a b c d ac bd ab cd t a' b' c' d' ac' bd' ab' cd' t' a₀ b₀ c₀ d₀ ac₀ bd₀ ab₀ cd₀ t₀ : B}
    (na : a ≅ a') (nb : b ≅ b') (nc : c ≅ c') (nd : d ≅ d') (nac : ac ≅ ac') (nbd : bd ≅ bd')
    (nab : ab ≅ ab') (ncd : cd ≅ cd') (nt : t ≅ t') (ea : a = a₀) (eb : b = b₀) (ec : c = c₀)
    (ed : d = d₀) (eac : ac = ac₀) (ebd : bd = bd₀) (eab : ab = ab₀) (ecd : cd = cd₀)
    (et : t = t₀)
    (η₀ : a₀ ⊗ b₀ ⟶ ab₀) (η₂ : c₀ ⊗ d₀ ⟶ cd₀) (η₁ : ac₀ ⊗ bd₀ ⟶ t₀) (C₁ : ab ⊗ cd ⟶ t)
    (C₂ : a ⊗ c ⟶ ac) (C₀ : b ⊗ d ⟶ bd)
    (h : (η₀ ⊗ₘ η₂) ≫ (eqToHom eab.symm ⊗ₘ eqToHom ecd.symm) ≫ C₁ ≫ eqToHom et =
      tensorμ a₀ b₀ c₀ d₀ ≫
        (((eqToHom ea.symm ⊗ₘ eqToHom ec.symm) ≫ C₂ ≫ eqToHom eac) ⊗ₘ
          ((eqToHom eb.symm ⊗ₘ eqToHom ed.symm) ≫ C₀ ≫ eqToHom ebd)) ≫ η₁) :
    (((na.inv ⊗ₘ nb.inv) ≫
          ((eqToHom ea ⊗ₘ eqToHom eb) ≫ η₀ ≫ eqToHom eab.symm) ≫ nab.hom) ⊗ₘ
        ((nc.inv ⊗ₘ nd.inv) ≫
          ((eqToHom ec ⊗ₘ eqToHom ed) ≫ η₂ ≫ eqToHom ecd.symm) ≫ ncd.hom)) ≫
      ((nab.inv ⊗ₘ ncd.inv) ≫ C₁ ≫ nt.hom) =
    tensorμ a' b' c' d' ≫
      (((na.inv ⊗ₘ nc.inv) ≫ C₂ ≫ nac.hom) ⊗ₘ ((nb.inv ⊗ₘ nd.inv) ≫ C₀ ≫ nbd.hom)) ≫
        ((nac.inv ⊗ₘ nbd.inv) ≫
          ((eqToHom eac ⊗ₘ eqToHom ebd) ≫ η₁ ≫ eqToHom et.symm) ≫ nt.hom) := by
  subst ea eb ec ed eac ebd eab ecd et
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, id_tensorHom_id] at h ⊢
  have hL : (((na.inv ⊗ₘ nb.inv) ≫ η₀ ≫ nab.hom) ⊗ₘ ((nc.inv ⊗ₘ nd.inv) ≫ η₂ ≫ ncd.hom)) ≫
        (nab.inv ⊗ₘ ncd.inv) =
      ((na.inv ⊗ₘ nb.inv) ⊗ₘ (nc.inv ⊗ₘ nd.inv)) ≫ (η₀ ⊗ₘ η₂) := by
    simp only [Category.assoc, tensorHom_comp_tensorHom, Iso.hom_inv_id, Category.comp_id]
  have hR : tensorμ a' b' c' d' ≫
      (((na.inv ⊗ₘ nc.inv) ≫ C₂ ≫ nac.hom) ⊗ₘ ((nb.inv ⊗ₘ nd.inv) ≫ C₀ ≫ nbd.hom)) ≫
        (nac.inv ⊗ₘ nbd.inv) =
      ((na.inv ⊗ₘ nb.inv) ⊗ₘ (nc.inv ⊗ₘ nd.inv)) ≫ tensorμ a b c d ≫ (C₂ ⊗ₘ C₀) := by
    rw [tensorμ_natural_assoc]
    simp only [Category.assoc, tensorHom_comp_tensorHom, Iso.hom_inv_id, Category.comp_id]
  rw [← Category.assoc, hL]
  simp only [Category.assoc]
  rw [reassoc_of% hR, reassoc_of% h]

end Transport

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 3)} (hX : IsCompleteNFoldSegal X) (x : X.Obj)

/-- The comparison of a chain of one with its value. -/
def oneValueIso : 𝟭 (hoCat (endChainSpace (X.homSpace x x) (X.idHom x) ⦋1⦌)) ≅
    edgeFunctor (X.homSpace x x) (X.idHom x) (fromArrow (X.idHom x)) (𝟙 ⦋1⦌) :=
  eqToIso ((congrArg hoCat.map ((endChains _ (X.idHom x)).map_id (op ⦋1⦌))).trans
    (hoCat.map_id _)).symm ≪≫ edgeValueIso (X.idHom x) (𝟙 ⦋1⦌)

/-- The comparison of a chain of one with its value, at a chain. -/
theorem oneValueIso_app_hom
    (z : hoCat (endChainSpace (X.homSpace x x) (X.idHom x) ⦋1⦌))
    (e : z = (hoCat.map (endChainsMap (X.idHom x) (𝟙 ⦋1⦌))).obj z) :
    ((oneValueIso x).app z).hom =
      eqToHom e ≫ ((edgeValueIso (X.idHom x) (𝟙 ⦋1⦌)).app z).hom := by
  exact congrArg (· ≫ ((edgeValueIso (X.idHom x) (𝟙 ⦋1⦌)).app z).hom)
    (eqToHom_app ((congrArg hoCat.map ((endChains _ (X.idHom x)).map_id (op ⦋1⦌))).trans
      (hoCat.map_id _)).symm z)

/-- The value at an edge is the value of that edge as a chain of one. -/
theorem edgeValueIso_eq_oneValueIso {b : SimplexCategory} (g : ⦋1⦌ ⟶ b)
    (T : hoCat (endChainSpace (X.homSpace x x) (X.idHom x) b)) {z}
    (hz : (hoCat.map (endChainsMap (X.idHom x) g)).obj T = z)
    (he : (edgeFunctor (X.homSpace x x) (X.idHom x) (fromArrow (X.idHom x)) g).obj T =
      (edgeFunctor (X.homSpace x x) (X.idHom x) (fromArrow (X.idHom x)) (𝟙 ⦋1⦌)).obj z) :
    ((edgeValueIso (X.idHom x) g).app T).hom ≫ eqToHom he =
      eqToHom hz ≫ ((oneValueIso x).app z).hom := by
  subst hz
  have h := edgeValueIso_comp (X.idHom x) g (Category.id_comp g) T
  simp only [edgeCompIso, eqToIso.hom] at h
  rw [oneValueIso_app_hom x _ (map_endChainsMap_obj (X.idHom x) g (Category.id_comp g) T).symm,
    eqToHom_refl, Category.id_comp]
  exact h

/-- The functor of a column. -/
abbrev columnFunctor {a : ℕ} (f : ⦋1⦌ ⟶ ⦋a⦌) :
    hoCat (gridSpace X x ⦋a⦌ ⦋1⦌) ⥤ hoCat (endChainSpace (X.homSpace x x) (X.idHom x) ⦋1⦌) :=
  hoCat.map (gridColumn X x f)

/-- The value at a cell of a grid one long along the loops. -/
def cellOneIso {a : ℕ} (f : ⦋1⦌ ⟶ ⦋a⦌) :
    columnFunctor x f ≅ cellFunctor X x (fromArrow (X.idHom x)) f (𝟙 ⦋1⦌) :=
  (columnFunctor x f).rightUnitor.symm ≪≫ Functor.isoWhiskerLeft _ (oneValueIso x)

/-- The value at a cell, at a grid. -/
theorem cellOneIso_app {a : ℕ} (f : ⦋1⦌ ⟶ ⦋a⦌) (T : hoCat (gridSpace X x ⦋a⦌ ⦋1⦌)) :
    (cellOneIso x f).app T = (oneValueIso x).app ((columnFunctor x f).obj T) :=
  Iso.ext (Category.id_comp _)

section Product

variable (η : letI := endMonoidal (X.idHom x) (isCompleteNFoldSegal_homSpace hX x x)
  (columnFunctor x (SimplexCategory.δ (2 : Fin 3))).prod'
      (columnFunctor x (SimplexCategory.δ (0 : Fin 3))) ⋙
        tensor (hoCat (endChainSpace (X.homSpace x x) (X.idHom x) ⦋1⦌)) ≅
    columnFunctor x (SimplexCategory.δ (1 : Fin 3)))

/-- Composition along `x`, with values at cells. -/
def horizontalProduct : letI := endMonoidal (X.idHom x) (isCompleteNFoldSegal_homSpace hX x x)
    (cellFunctor X x (fromArrow (X.idHom x)) (SimplexCategory.δ (2 : Fin 3)) (𝟙 ⦋1⦌)).prod'
        (cellFunctor X x (fromArrow (X.idHom x)) (SimplexCategory.δ (0 : Fin 3)) (𝟙 ⦋1⦌)) ⋙
          tensor (hoCat (endChainSpace (X.homSpace x x) (X.idHom x) ⦋1⦌)) ≅
      cellFunctor X x (fromArrow (X.idHom x)) (SimplexCategory.δ (1 : Fin 3)) (𝟙 ⦋1⦌) :=
  letI := endMonoidal (X.idHom x) (isCompleteNFoldSegal_homSpace hX x x)
  Functor.isoWhiskerRight (NatIso.ofComponents
      (fun T => Iso.prod ((cellOneIso x (SimplexCategory.δ (2 : Fin 3))).app T).symm
        ((cellOneIso x (SimplexCategory.δ (0 : Fin 3))).app T).symm)
      (fun f => Prod.ext ((cellOneIso x (SimplexCategory.δ (2 : Fin 3))).inv.naturality f)
        ((cellOneIso x (SimplexCategory.δ (0 : Fin 3))).inv.naturality f))) _ ≪≫
    η ≪≫ cellOneIso x (SimplexCategory.δ (1 : Fin 3))

/-- The product of the two columns of a grid one long along the loops. -/
def cellProduct (U : hoCat (gridSpace X x ⦋2⦌ ⦋1⦌)) :
    letI := endMonoidal (X.idHom x) (isCompleteNFoldSegal_homSpace hX x x)
    (hoCat.map (gridColumn X x (SimplexCategory.δ (2 : Fin 3)))).obj U ⊗
        (hoCat.map (gridColumn X x (SimplexCategory.δ (0 : Fin 3)))).obj U ⟶
      (hoCat.map (gridColumn X x (SimplexCategory.δ (1 : Fin 3)))).obj U :=
  η.hom.app U

/-- The product of the two columns is natural. -/
theorem cellProduct_naturality {U V : (rowDiagram hX x 2).Underlying} (c : U ⟶ V) :
    letI := (loopDiagram hX x).monoidalCategory
    ((ChainDiagram.functor (columnMap hX x (SimplexCategory.δ (2 : Fin 3)))).map c ⊗ₘ
        (ChainDiagram.functor (columnMap hX x (SimplexCategory.δ (0 : Fin 3)))).map c) ≫
          cellProduct hX x η V =
      cellProduct hX x η U ≫
        (ChainDiagram.functor (columnMap hX x (SimplexCategory.δ (1 : Fin 3)))).map c :=
  η.hom.naturality c

/-- Composition along `x` at a grid one long along the loops. -/
theorem horizontalProduct_app (U : hoCat (gridSpace X x ⦋2⦌ ⦋1⦌)) :
    letI := endMonoidal (X.idHom x) (isCompleteNFoldSegal_homSpace hX x x)
    ((horizontalProduct hX x η).app U).hom =
      (((cellOneIso x (SimplexCategory.δ (2 : Fin 3))).app U).inv ⊗ₘ
          ((cellOneIso x (SimplexCategory.δ (0 : Fin 3))).app U).inv) ≫
        η.hom.app U ≫ ((cellOneIso x (SimplexCategory.δ (1 : Fin 3))).app U).hom := rfl

omit hX in
/-- A cell of a grid, read in the row of the cell. -/
theorem map_column_row {b : SimplexCategory} (f : ⦋1⦌ ⟶ ⦋2⦌) (g : ⦋1⦌ ⟶ b)
    (T : hoCat (gridSpace X x ⦋2⦌ b)) :
    (hoCat.map (endChainsMap (X.idHom x) g)).obj ((hoCat.map (gridColumn X x f)).obj T) =
      (hoCat.map (gridColumn X x f)).obj ((hoCat.map (endChainsMap (idChain X x ⦋2⦌) g)).obj T) :=
  (endChainsMap_obj_push (chainEdge x f) (objMap_chainEdge_idChain x f) g T).symm

/-- Composition along `x` at a row of a grid two long along `x`. -/
theorem horizontalIsoAt_row {b : SimplexCategory} (g : ⦋1⦌ ⟶ b)
    (T : hoCat (gridSpace X x ⦋2⦌ b)) :
    letI := endMonoidal (X.idHom x) (isCompleteNFoldSegal_homSpace hX x x)
    (horizontalIsoAt X x (fromArrow (X.idHom x)) (horizontalProduct hX x η) (𝟙 ⦋2⦌) g
        (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) T).hom =
      (((edgeValueIso (X.idHom x) g).app
            ((hoCat.map (gridColumn X x (SimplexCategory.δ (2 : Fin 3)))).obj T)).inv ⊗ₘ
          ((edgeValueIso (X.idHom x) g).app
            ((hoCat.map (gridColumn X x (SimplexCategory.δ (0 : Fin 3)))).obj T)).inv) ≫
        ((eqToHom (map_column_row x (SimplexCategory.δ (2 : Fin 3)) g T) ⊗ₘ
            eqToHom (map_column_row x (SimplexCategory.δ (0 : Fin 3)) g T)) ≫
          cellProduct hX x η ((hoCat.map (endChainsMap (idChain X x ⦋2⦌) g)).obj T) ≫
            eqToHom (map_column_row x (SimplexCategory.δ (1 : Fin 3)) g T).symm) ≫
        ((edgeValueIso (X.idHom x) g).app
          ((hoCat.map (gridColumn X x (SimplexCategory.δ (1 : Fin 3)))).obj T)).hom := by
  let := endMonoidal (X.idHom x) (isCompleteNFoldSegal_homSpace hX x x)
  have hU : (hoCat.map (gridMap X x (𝟙 ⦋2⦌) g)).obj T =
      (hoCat.map (endChainsMap (idChain X x ⦋2⦌) g)).obj T :=
    Functor.congr_obj (map_gridMap_id x g) T
  simp only [horizontalIsoAt, cellCompIso, Iso.trans_hom, Iso.symm_hom,
    MonoidalCategory.tensorIso_hom, eqToIso.hom, eqToIso.inv]
  rw [horizontalProduct_app]
  have hz : ∀ f : ⦋1⦌ ⟶ ⦋2⦌, (hoCat.map (endChainsMap (X.idHom x) g)).obj
      ((hoCat.map (gridColumn X x f)).obj T) =
        (hoCat.map (gridColumn X x f)).obj
          ((hoCat.map (gridMap X x (𝟙 ⦋2⦌) g)).obj T) :=
    fun f => (map_column_row x f g T).trans (congrArg (hoCat.map (gridColumn X x f)).obj hU.symm)
  refine (conjugate_cell _ _ _
    ((edgeValueIso (X.idHom x) g).app
      ((hoCat.map (gridColumn X x (SimplexCategory.δ (2 : Fin 3)))).obj T))
    ((edgeValueIso (X.idHom x) g).app
      ((hoCat.map (gridColumn X x (SimplexCategory.δ (0 : Fin 3)))).obj T))
    ((edgeValueIso (X.idHom x) g).app
      ((hoCat.map (gridColumn X x (SimplexCategory.δ (1 : Fin 3)))).obj T))
    ((cellOneIso x (SimplexCategory.δ (2 : Fin 3))).app ((hoCat.map (gridMap X x (𝟙 ⦋2⦌) g)).obj T))
    ((cellOneIso x (SimplexCategory.δ (0 : Fin 3))).app ((hoCat.map (gridMap X x (𝟙 ⦋2⦌) g)).obj T))
    ((cellOneIso x (SimplexCategory.δ (1 : Fin 3))).app
      ((hoCat.map (gridMap X x (𝟙 ⦋2⦌) g)).obj T))
    (η.hom.app ((hoCat.map (gridMap X x (𝟙 ⦋2⦌) g)).obj T))
    (hz _) (hz _) (hz _) ?_ ?_ ?_).trans ?_
  · rw [cellOneIso_app]; exact edgeValueIso_eq_oneValueIso x g _ _ _
  · rw [cellOneIso_app]; exact edgeValueIso_eq_oneValueIso x g _ _ _
  · rw [cellOneIso_app]; exact edgeValueIso_eq_oneValueIso x g _ _ _
  · rw [comparison_congr (P := hoCat (gridSpace X x ⦋2⦌ ⦋1⦌))
      (F₂ := fun V => (columnFunctor x (SimplexCategory.δ (2 : Fin 3))).obj V)
      (F₀ := fun V => (columnFunctor x (SimplexCategory.δ (0 : Fin 3))).obj V)
      (F₁ := fun V => (columnFunctor x (SimplexCategory.δ (1 : Fin 3))).obj V)
      (fun V => η.hom.app V) hU (hz _) (hz _) (hz _).symm (map_column_row x _ g T)
      (map_column_row x _ g T) (map_column_row x _ g T).symm]
    rfl

section Interchange

variable (br : letI := endMonoidal (X.idHom x) (isCompleteNFoldSegal_homSpace hX x x)
    BraidedCategory (hoCat (endChainSpace (X.homSpace x x) (X.idHom x) ⦋1⦌)))

set_option maxHeartbeats 1600000 in
-- matching the grids with the diagrams of their columns unfolds both structures
/-- **The interchange law of grids.** -/
theorem horizontal_interchange
    (hη : ChainDiagram.InterchangesTensorators (P := rowDiagram hX x 2) (Q := loopDiagram hX x)
      (columnMap hX x (SimplexCategory.δ (2 : Fin 3)))
      (columnMap hX x (SimplexCategory.δ (0 : Fin 3)))
      (columnMap hX x (SimplexCategory.δ (1 : Fin 3))) br (cellProduct hX x η))
    (T : hoCat (gridSpace X x ⦋2⦌ ⦋2⦌)) :
    letI := endMonoidal (X.idHom x) (isCompleteNFoldSegal_homSpace hX x x)
    letI := br
    ((horizontalIsoAt X x (fromArrow (X.idHom x)) (horizontalProduct hX x η) (𝟙 ⦋2⦌)
          (SimplexCategory.δ (0 : Fin 3))
          (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) T).hom ⊗ₘ
        (horizontalIsoAt X x (fromArrow (X.idHom x)) (horizontalProduct hX x η) (𝟙 ⦋2⦌)
          (SimplexCategory.δ (2 : Fin 3))
          (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) T).hom) ≫
      (compositeIsoAt (X.homSpace x x) (X.idHom x) (fromArrow (X.idHom x))
        (endTensorIso (X.idHom x) (isCompleteNFoldSegal_homSpace hX x x)) (𝟙 ⦋2⦌)
        (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
        ((hoCat.map (gridColumn X x (SimplexCategory.δ (1 : Fin 3)))).obj T)).hom =
    tensorμ ((cellFunctor X x (fromArrow (X.idHom x)) (SimplexCategory.δ (2 : Fin 3))
          (SimplexCategory.δ (0 : Fin 3))).obj T)
        ((cellFunctor X x (fromArrow (X.idHom x)) (SimplexCategory.δ (0 : Fin 3))
          (SimplexCategory.δ (0 : Fin 3))).obj T)
        ((cellFunctor X x (fromArrow (X.idHom x)) (SimplexCategory.δ (2 : Fin 3))
          (SimplexCategory.δ (2 : Fin 3))).obj T)
        ((cellFunctor X x (fromArrow (X.idHom x)) (SimplexCategory.δ (0 : Fin 3))
          (SimplexCategory.δ (2 : Fin 3))).obj T) ≫
      ((compositeIsoAt (X.homSpace x x) (X.idHom x) (fromArrow (X.idHom x))
          (endTensorIso (X.idHom x) (isCompleteNFoldSegal_homSpace hX x x)) (𝟙 ⦋2⦌)
          (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
          ((hoCat.map (gridColumn X x (SimplexCategory.δ (2 : Fin 3)))).obj T)).hom ⊗ₘ
        (compositeIsoAt (X.homSpace x x) (X.idHom x) (fromArrow (X.idHom x))
          (endTensorIso (X.idHom x) (isCompleteNFoldSegal_homSpace hX x x)) (𝟙 ⦋2⦌)
          (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
          ((hoCat.map (gridColumn X x (SimplexCategory.δ (0 : Fin 3)))).obj T)).hom) ≫
        (horizontalIsoAt X x (fromArrow (X.idHom x)) (horizontalProduct hX x η) (𝟙 ⦋2⦌)
          (SimplexCategory.δ (1 : Fin 3))
          (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) T).hom := by
  let := endMonoidal (X.idHom x) (isCompleteNFoldSegal_homSpace hX x x)
  let := br
  rw [horizontalIsoAt_row, horizontalIsoAt_row, horizontalIsoAt_row, compositeIsoAt_endTensorIso,
    compositeIsoAt_endTensorIso, compositeIsoAt_endTensorIso]
  refine interchange_conjugate
    ((edgeValueIso (X.idHom x) (SimplexCategory.δ (0 : Fin 3))).app
      ((hoCat.map (gridColumn X x (SimplexCategory.δ (2 : Fin 3)))).obj T))
    ((edgeValueIso (X.idHom x) (SimplexCategory.δ (0 : Fin 3))).app
      ((hoCat.map (gridColumn X x (SimplexCategory.δ (0 : Fin 3)))).obj T))
    ((edgeValueIso (X.idHom x) (SimplexCategory.δ (2 : Fin 3))).app
      ((hoCat.map (gridColumn X x (SimplexCategory.δ (2 : Fin 3)))).obj T))
    ((edgeValueIso (X.idHom x) (SimplexCategory.δ (2 : Fin 3))).app
      ((hoCat.map (gridColumn X x (SimplexCategory.δ (0 : Fin 3)))).obj T))
    ((edgeValueIso (X.idHom x) (SimplexCategory.δ (1 : Fin 3))).app
      ((hoCat.map (gridColumn X x (SimplexCategory.δ (2 : Fin 3)))).obj T))
    ((edgeValueIso (X.idHom x) (SimplexCategory.δ (1 : Fin 3))).app
      ((hoCat.map (gridColumn X x (SimplexCategory.δ (0 : Fin 3)))).obj T))
    ((edgeValueIso (X.idHom x) (SimplexCategory.δ (0 : Fin 3))).app
      ((hoCat.map (gridColumn X x (SimplexCategory.δ (1 : Fin 3)))).obj T))
    ((edgeValueIso (X.idHom x) (SimplexCategory.δ (2 : Fin 3))).app
      ((hoCat.map (gridColumn X x (SimplexCategory.δ (1 : Fin 3)))).obj T))
    ((edgeValueIso (X.idHom x) (SimplexCategory.δ (1 : Fin 3))).app
      ((hoCat.map (gridColumn X x (SimplexCategory.δ (1 : Fin 3)))).obj T))
    (map_column_row x (SimplexCategory.δ (2 : Fin 3)) (SimplexCategory.δ (0 : Fin 3)) T)
    (map_column_row x (SimplexCategory.δ (0 : Fin 3)) (SimplexCategory.δ (0 : Fin 3)) T)
    (map_column_row x (SimplexCategory.δ (2 : Fin 3)) (SimplexCategory.δ (2 : Fin 3)) T)
    (map_column_row x (SimplexCategory.δ (0 : Fin 3)) (SimplexCategory.δ (2 : Fin 3)) T)
    (map_column_row x (SimplexCategory.δ (2 : Fin 3)) (SimplexCategory.δ (1 : Fin 3)) T)
    (map_column_row x (SimplexCategory.δ (0 : Fin 3)) (SimplexCategory.δ (1 : Fin 3)) T)
    (map_column_row x (SimplexCategory.δ (1 : Fin 3)) (SimplexCategory.δ (0 : Fin 3)) T)
    (map_column_row x (SimplexCategory.δ (1 : Fin 3)) (SimplexCategory.δ (2 : Fin 3)) T)
    (map_column_row x (SimplexCategory.δ (1 : Fin 3)) (SimplexCategory.δ (1 : Fin 3)) T)
    (cellProduct hX x η
      ((hoCat.map (endChainsMap (idChain X x ⦋2⦌)
        (SimplexCategory.δ (0 : Fin 3)))).obj T))
    (cellProduct hX x η
      ((hoCat.map (endChainsMap (idChain X x ⦋2⦌)
        (SimplexCategory.δ (2 : Fin 3)))).obj T))
    (cellProduct hX x η
      ((hoCat.map (endChainsMap (idChain X x ⦋2⦌)
        (SimplexCategory.δ (1 : Fin 3)))).obj T))
    (ChainDiagram.compIso (P := loopDiagram hX x) (𝟙 ⦋2⦌) (Category.comp_id _)
      (Category.comp_id _) (Category.comp_id _)
      ((hoCat.map (gridColumn X x (SimplexCategory.δ (1 : Fin 3)))).obj T)).hom
    (ChainDiagram.compIso (P := loopDiagram hX x) (𝟙 ⦋2⦌) (Category.comp_id _)
      (Category.comp_id _) (Category.comp_id _)
      ((hoCat.map (gridColumn X x (SimplexCategory.δ (2 : Fin 3)))).obj T)).hom
    (ChainDiagram.compIso (P := loopDiagram hX x) (𝟙 ⦋2⦌) (Category.comp_id _)
      (Category.comp_id _) (Category.comp_id _)
      ((hoCat.map (gridColumn X x (SimplexCategory.δ (0 : Fin 3)))).obj T)).hom
    ?_
  exact ChainDiagram.compIso_interchange (P := rowDiagram hX x 2) (Q := loopDiagram hX x)
    (columnMap hX x (SimplexCategory.δ (2 : Fin 3)))
    (columnMap hX x (SimplexCategory.δ (0 : Fin 3)))
    (columnMap hX x (SimplexCategory.δ (1 : Fin 3))) br (cellProduct hX x η)
    (cellProduct_naturality hX x η) hη T
    (fun Φ g => Functor.congr_obj (ChainDiagram.levelMap_comp_levelFunctor Φ g) T)

end Interchange

section Units

variable (t : letI := endMonoidal (X.idHom x) (isCompleteNFoldSegal_homSpace hX x x)
  ∀ W : hoCat (gridSpace X x ⦋0⦌ ⦋1⦌), (columnFunctor x (SimplexCategory.σ (0 : Fin 1))).obj W ≅
    𝟙_ (hoCat (endChainSpace (X.homSpace x x) (X.idHom x) ⦋1⦌)))

/-- **The left unit law of composition along `x`.** -/
theorem horizontal_left_unit (T : hoCat (gridSpace X x ⦋1⦌ ⦋1⦌))
    {U : hoCat (gridSpace X x ⦋2⦌ ⦋1⦌)} {W : hoCat (gridSpace X x ⦋0⦌ ⦋1⦌)}
    (hU : (hoCat.map (gridMap X x (SimplexCategory.σ (0 : Fin 2)) (𝟙 ⦋1⦌))).obj T = U)
    (hW : (hoCat.map (gridMap X x (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋1⦌))).obj T = W)
    (ea : (columnFunctor x (SimplexCategory.δ (2 : Fin 3))).obj U =
      (columnFunctor x (SimplexCategory.σ (0 : Fin 1))).obj W)
    (eb : (columnFunctor x (SimplexCategory.δ (0 : Fin 3))).obj U =
      (columnFunctor x (𝟙 ⦋1⦌)).obj T)
    (er : (columnFunctor x (SimplexCategory.δ (1 : Fin 3))).obj U =
      (columnFunctor x (𝟙 ⦋1⦌)).obj T)
    (hη : letI := endMonoidal (X.idHom x) (isCompleteNFoldSegal_homSpace hX x x)
      cellProduct hX x η U ≫ eqToHom er = ((eqToHom ea ≫ (t W).hom) ⊗ₘ eqToHom eb) ≫
        (λ_ ((columnFunctor x (𝟙 ⦋1⦌)).obj T)).hom) :
    letI := endMonoidal (X.idHom x) (isCompleteNFoldSegal_homSpace hX x x)
    (λ_ ((cellFunctor X x (fromArrow (X.idHom x)) (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)).obj T)).hom =
      ((((t ((hoCat.map (gridMap X x (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋1⦌))).obj T)).inv ≫
            ((cellOneIso x (SimplexCategory.σ (0 : Fin 1))).app
              ((hoCat.map (gridMap X x (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋1⦌))).obj T)).hom) ≫
          (cellCompIso X x (fromArrow (X.idHom x)) (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋1⦌) rfl
            (Category.id_comp _) T).inv) ▷
            (cellFunctor X x (fromArrow (X.idHom x)) (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)).obj T) ≫
        (horizontalIsoAt X x (fromArrow (X.idHom x)) (horizontalProduct hX x η)
          (SimplexCategory.σ (0 : Fin 2)) (𝟙 ⦋1⦌)
          (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
          (by ext i; fin_cases i <;> rfl) T).hom := by
  let := endMonoidal (X.idHom x) (isCompleteNFoldSegal_homSpace hX x x)
  subst hU hW
  simp only [horizontalIsoAt, cellCompIso, Iso.trans_hom, Iso.symm_hom,
    MonoidalCategory.tensorIso_hom, eqToIso.hom, eqToIso.inv]
  rw [horizontalProduct_app, cellOneIso_app, cellOneIso_app, cellOneIso_app, cellOneIso_app]
  exact leftUnit_transport (fun z => (oneValueIso x).app z) (t _) _ ea eb er hη _ _ _ _

/-- **The right unit law of composition along `x`.** -/
theorem horizontal_right_unit (T : hoCat (gridSpace X x ⦋1⦌ ⦋1⦌))
    {U : hoCat (gridSpace X x ⦋2⦌ ⦋1⦌)} {W : hoCat (gridSpace X x ⦋0⦌ ⦋1⦌)}
    (hU : (hoCat.map (gridMap X x (SimplexCategory.σ (1 : Fin 2)) (𝟙 ⦋1⦌))).obj T = U)
    (hW : (hoCat.map (gridMap X x (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋1⦌))).obj T = W)
    (ea : (columnFunctor x (SimplexCategory.δ (2 : Fin 3))).obj U =
      (columnFunctor x (𝟙 ⦋1⦌)).obj T)
    (eb : (columnFunctor x (SimplexCategory.δ (0 : Fin 3))).obj U =
      (columnFunctor x (SimplexCategory.σ (0 : Fin 1))).obj W)
    (er : (columnFunctor x (SimplexCategory.δ (1 : Fin 3))).obj U =
      (columnFunctor x (𝟙 ⦋1⦌)).obj T)
    (hη : letI := endMonoidal (X.idHom x) (isCompleteNFoldSegal_homSpace hX x x)
      cellProduct hX x η U ≫ eqToHom er = (eqToHom ea ⊗ₘ (eqToHom eb ≫ (t W).hom)) ≫
        (ρ_ ((columnFunctor x (𝟙 ⦋1⦌)).obj T)).hom) :
    letI := endMonoidal (X.idHom x) (isCompleteNFoldSegal_homSpace hX x x)
    (ρ_ ((cellFunctor X x (fromArrow (X.idHom x)) (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)).obj T)).hom =
      ((cellFunctor X x (fromArrow (X.idHom x)) (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)).obj T ◁
          (((t ((hoCat.map (gridMap X x (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋1⦌))).obj T)).inv ≫
              ((cellOneIso x (SimplexCategory.σ (0 : Fin 1))).app
                ((hoCat.map (gridMap X x (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋1⦌))).obj T)).hom) ≫
            (cellCompIso X x (fromArrow (X.idHom x)) (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋1⦌) rfl
              (Category.id_comp _) T).inv)) ≫
        (horizontalIsoAt X x (fromArrow (X.idHom x)) (horizontalProduct hX x η)
          (SimplexCategory.σ (1 : Fin 2)) (𝟙 ⦋1⦌)
          (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
          (by ext i; fin_cases i <;> rfl) T).hom := by
  let := endMonoidal (X.idHom x) (isCompleteNFoldSegal_homSpace hX x x)
  subst hU hW
  simp only [horizontalIsoAt, cellCompIso, Iso.trans_hom, Iso.symm_hom,
    MonoidalCategory.tensorIso_hom, eqToIso.hom, eqToIso.inv]
  rw [horizontalProduct_app, cellOneIso_app, cellOneIso_app, cellOneIso_app, cellOneIso_app]
  exact rightUnit_transport (fun z => (oneValueIso x).app z) (t _) _ ea eb er hη _ _ _ _

end Units

end Product

/-- The column functors of a face. -/
theorem columnFunctor_face {a a' : ℕ} (φ : ⦋a'⦌ ⟶ ⦋a⦌) (f : ⦋1⦌ ⟶ ⦋a'⦌) {c : ⦋1⦌ ⟶ ⦋a⦌}
    (hc : f ≫ φ = c) (T : (rowDiagram hX x a).Underlying) :
    (columnFunctor x f).obj ((ChainDiagram.functor (rowFace hX x φ)).obj T) =
      (columnFunctor x c).obj T :=
  Functor.congr_obj (congrArg (fun Φ => ChainDiagram.functor Φ)
    (rowFace_comp_columnMap hX x φ f hc) :) T

include hX in
/-- **Every object of a complete fold Segal space has a category of endomorphisms of its
identity.** -/
theorem exists_loopComparisons :
    ∃ (B : Type u) (_ : Category.{u} B) (_ : MonoidalCategory B) (_ : BraidedCategory B),
      Nonempty (GridComparisons X x B) := by
  let := endMonoidal (X.idHom x) (isCompleteNFoldSegal_homSpace hX x x)
  let := (loopDiagram hX x).monoidalCategory
  let := (rowDiagram hX x 1).monoidalCategory
  let := (rowDiagram hX x 2).monoidalCategory
  let := fun f : ⦋1⦌ ⟶ ⦋2⦌ => ChainDiagram.functorMonoidal (columnMap hX x f)
  let := ChainDiagram.functorMonoidal (columnMap hX x (𝟙 ⦋1⦌))
  let := ChainDiagram.functorMonoidal (rowFace hX x (SimplexCategory.σ (1 : Fin 2)))
  let := ChainDiagram.functorMonoidal (rowFace hX x (SimplexCategory.σ (0 : Fin 2)))
  have := isEquivalence_column_one hX x
  have := isEquivalence_columnPair hX x
  obtain ⟨a, hae, ha⟩ := ChainDiagram.exists_functor_iso_comp
    (rowFace hX x (SimplexCategory.σ (1 : Fin 2)))
    (columnMap hX x (SimplexCategory.δ (2 : Fin 3)))
    (rowFace_comp_columnMap hX x _ _ (c := 𝟙 ⦋1⦌) (by ext i; fin_cases i <;> rfl))
  obtain ⟨k, hke, hk⟩ := ChainDiagram.exists_functor_iso_comp
    (rowFace hX x (SimplexCategory.σ (1 : Fin 2)))
    (columnMap hX x (SimplexCategory.δ (1 : Fin 3)))
    (rowFace_comp_columnMap hX x _ _ (c := 𝟙 ⦋1⦌) (by ext i; fin_cases i <;> rfl))
  obtain ⟨a', hae', ha'⟩ := ChainDiagram.exists_functor_iso_comp
    (rowFace hX x (SimplexCategory.σ (0 : Fin 2)))
    (columnMap hX x (SimplexCategory.δ (0 : Fin 3)))
    (rowFace_comp_columnMap hX x _ _ (c := 𝟙 ⦋1⦌) (by ext i; fin_cases i <;> rfl))
  obtain ⟨k', hke', hk'⟩ := ChainDiagram.exists_functor_iso_comp
    (rowFace hX x (SimplexCategory.σ (0 : Fin 2)))
    (columnMap hX x (SimplexCategory.δ (1 : Fin 3)))
    (rowFace_comp_columnMap hX x _ _ (c := 𝟙 ⦋1⦌) (by ext i; fin_cases i <;> rfl))
  obtain ⟨t, ht, htμ⟩ := ChainDiagram.exists_trivialisation
    (columnMap hX x (SimplexCategory.σ (0 : Fin 1))) (unique_hom_rowZero hX x)
  obtain ⟨bt, hbt, hbμ⟩ := ChainDiagram.exists_functor_iso_unit
    (rowFace hX x (SimplexCategory.δ (0 : Fin 2)))
    (columnMap hX x (SimplexCategory.σ (0 : Fin 1)))
    (rowFace_comp_columnMap hX x (SimplexCategory.δ (0 : Fin 2)) _ rfl) t ht htμ
  obtain ⟨bt', hbt', hbμ'⟩ := ChainDiagram.exists_functor_iso_unit
    (rowFace hX x (SimplexCategory.δ (1 : Fin 2)))
    (columnMap hX x (SimplexCategory.σ (0 : Fin 1)))
    (rowFace_comp_columnMap hX x (SimplexCategory.δ (1 : Fin 2)) _ rfl) t ht htμ
  let := ChainDiagram.functorMonoidal
    (columnMap hX x (SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (0 : Fin 2)))
  let := ChainDiagram.functorMonoidal
    (columnMap hX x (SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (1 : Fin 2)))
  obtain ⟨b₀, hbe, hb⟩ := ChainDiagram.exists_functor_iso_comp
    (rowFace hX x (SimplexCategory.σ (1 : Fin 2)))
    (columnMap hX x (SimplexCategory.δ (0 : Fin 3)))
    (rowFace_comp_columnMap hX x _ _
      (c := SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (0 : Fin 2))
      (by ext i; fin_cases i <;> rfl))
  obtain ⟨b₀', hbe', hb'⟩ := ChainDiagram.exists_functor_iso_comp
    (rowFace hX x (SimplexCategory.σ (0 : Fin 2)))
    (columnMap hX x (SimplexCategory.δ (2 : Fin 3)))
    (rowFace_comp_columnMap hX x _ _
      (c := SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (1 : Fin 2))
      (by ext i; fin_cases i <;> rfl))
  obtain ⟨br, η, hη, hηl, hηr⟩ := exists_braided_of_sections
    (ChainDiagram.functor (columnMap hX x (SimplexCategory.δ (2 : Fin 3))))
    (ChainDiagram.functor (columnMap hX x (SimplexCategory.δ (0 : Fin 3))))
    (ChainDiagram.functor (columnMap hX x (SimplexCategory.δ (1 : Fin 3))))
    (ChainDiagram.functor (columnMap hX x (𝟙 ⦋1⦌)))
    (ChainDiagram.functor (rowFace hX x (SimplexCategory.σ (1 : Fin 2))))
    (ChainDiagram.functor (rowFace hX x (SimplexCategory.σ (0 : Fin 2))))
    a (b₀ ≪≫ bt) k a' (b₀' ≪≫ bt') k' ha
    (fun T T' => by
      simp only [Iso.trans_hom, NatTrans.comp_app]
      rw [reassoc_of% (hb T T'), hbμ, tensorHom_comp_tensorHom_assoc])
    hk ha'
    (fun T T' => by
      simp only [Iso.trans_hom, NatTrans.comp_app]
      rw [reassoc_of% (hb' T T'), hbμ', tensorHom_comp_tensorHom_assoc])
    hk'
  let η' : (columnFunctor x (SimplexCategory.δ (2 : Fin 3))).prod'
      (columnFunctor x (SimplexCategory.δ (0 : Fin 3))) ⋙
        tensor (hoCat (endChainSpace (X.homSpace x x) (X.idHom x) ⦋1⦌)) ≅
      columnFunctor x (SimplexCategory.δ (1 : Fin 3)) := η
  let : @BraidedCategory (hoCat (endChainSpace (X.homSpace x x) (X.idHom x) ⦋1⦌)) _
      (endMonoidal (X.idHom x) (isCompleteNFoldSegal_homSpace hX x x)) := br
  refine ⟨hoCat (endChainSpace (X.homSpace x x) (X.idHom x) ⦋1⦌), inferInstance,
    endMonoidal (X.idHom x) (isCompleteNFoldSegal_homSpace hX x x), br, ⟨
    FurtherNotions.LoopUnits.ofInterchange
      (endComparisonsOfChains (X.idHom x) (isCompleteNFoldSegal_homSpace hX x x))
      (horizontalProduct hX x η')
      (NatIso.ofComponents
        (fun W => (t W).symm ≪≫ (cellOneIso x (SimplexCategory.σ (0 : Fin 1))).app W)
        (fun {W W'} f => unit_composite _ _ _ _ ?_
          ((cellOneIso x (SimplexCategory.σ (0 : Fin 1))).hom.naturality f)))
      ?left ?right
      (associatesAlong_of_interchange hX x _ _ _ ?left ?right
        (horizontal_interchange hX x η' br hη))
      fun T => by
        have h := horizontal_interchange hX x η' br hη T
        simp only [compositeIsoAt_id] at h
        exact h⟩⟩
  · refine (cancel_mono (t W').hom).1 ((t W').inv_hom_id.trans ?_)
    exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (ht f)).trans (t W).inv_hom_id)).symm
  case left =>
    intro (T : (rowDiagram hX x 1).Underlying)
    refine horizontal_left_unit hX x η' t T
      (Functor.congr_obj (map_gridMap_one hX x (SimplexCategory.σ (0 : Fin 2))) T)
      (Functor.congr_obj (map_gridMap_one hX x (SimplexCategory.δ (1 : Fin 2))) T)
      ((columnFunctor_face hX x _ _ (c := SimplexCategory.σ (0 : Fin 1) ≫
          SimplexCategory.δ (1 : Fin 2)) (by ext i; fin_cases i <;> rfl) T).trans
        (columnFunctor_face hX x _ _ rfl T).symm)
      (columnFunctor_face hX x _ _ (by ext i; fin_cases i <;> rfl) T)
      (columnFunctor_face hX x _ _ (by ext i; fin_cases i <;> rfl) T) ?_
    have h := hηr T
    simp only [Iso.trans_hom, NatTrans.comp_app] at h
    rw [hke', hbe', hbt', hae', eqToHom_trans_assoc] at h
    exact h
  case right =>
    intro (T : (rowDiagram hX x 1).Underlying)
    refine horizontal_right_unit hX x η' t T
      (Functor.congr_obj (map_gridMap_one hX x (SimplexCategory.σ (1 : Fin 2))) T)
      (Functor.congr_obj (map_gridMap_one hX x (SimplexCategory.δ (0 : Fin 2))) T)
      (columnFunctor_face hX x _ _ (by ext i; fin_cases i <;> rfl) T)
      ((columnFunctor_face hX x _ _ (c := SimplexCategory.σ (0 : Fin 1) ≫
          SimplexCategory.δ (0 : Fin 2)) (by ext i; fin_cases i <;> rfl) T).trans
        (columnFunctor_face hX x _ _ rfl T).symm)
      (columnFunctor_face hX x _ _ (by ext i; fin_cases i <;> rfl) T) ?_
    have h := hηl T
    simp only [Iso.trans_hom, NatTrans.comp_app] at h
    rw [hke, hbe, hbt, hae, eqToHom_trans_assoc] at h
    exact h

end HigherFusion

end
