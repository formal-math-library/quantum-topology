import Canon.CobordismProgram.CalabiYau
import Canon.Lemmas.HigherCat.HoArrow
import Canon.Lemmas.HigherCat.PathArrow

/-!
# Squares of arrows of paths

In every simplicial space an arrow that moves in a family commutes, in the homotopy category,
with the arrows of the paths of its two ends, and the four sides of a square of objects give
two pairs of arrows with one composite.  No Segal condition is used: the witnesses are degenerate
triangles with paths at their corners, slid along the family by the maximum of the interval.

## Main definitions

* `CobordismProgram.edgeWithPaths`: the class of an arrow with two paths from its ends.

## Main results

* `CobordismProgram.exists_isComposite_moving`
* `CobordismProgram.exists_isComposite_square`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat

noncomputable section

namespace CobordismProgram

variable {S S' : SimplicialObject SSet.{0}}

/-- The arrow of the homotopy category given by an arrow with paths from its two ends. -/
def edgeWithPaths (a : (S _⦋1⦌) _⦋0⦌) (p q : Δ[1] ⟶ S _⦋0⦌)
    (hp : intervalVertex 0 ≫ p = SSet.const (edgeSource S a))
    (hq : intervalVertex 0 ≫ q = SSet.const (edgeTarget S a)) : HoArrow S :=
  ⟨SSet.yonedaEquiv (intervalVertex 1 ≫ p), SSet.yonedaEquiv (intervalVertex 1 ≫ q),
    SSet.π₀.mk (SSet.yonedaEquiv (mapSpace.pathPoint S a p q hp (eq_const_yonedaEquiv _) hq
      (eq_const_yonedaEquiv _)))⟩

/-- The same class, with names for the ends of the paths. -/
theorem edgeWithPaths_eq {a : (S _⦋1⦌) _⦋0⦌} {p q : Δ[1] ⟶ S _⦋0⦌} {x y : (S _⦋0⦌) _⦋0⦌}
    (hp : intervalVertex 0 ≫ p = SSet.const (edgeSource S a))
    (hp₁ : intervalVertex 1 ≫ p = SSet.const x)
    (hq : intervalVertex 0 ≫ q = SSet.const (edgeTarget S a))
    (hq₁ : intervalVertex 1 ≫ q = SSet.const y) :
    edgeWithPaths a p q hp hq =
      ⟨x, y, SSet.π₀.mk (SSet.yonedaEquiv (mapSpace.pathPoint S a p q hp hp₁ hq hq₁))⟩ := by
  obtain rfl : x = SSet.yonedaEquiv (intervalVertex 1 ≫ p) := by
    rw [hp₁, SSet.yonedaEquiv_const]
  obtain rfl : y = SSet.yonedaEquiv (intervalVertex 1 ≫ q) := by
    rw [hq₁, SSet.yonedaEquiv_const]
  rfl

/-- The class depends on the arrow and the two paths only. -/
theorem edgeWithPaths_congr {a a' : (S _⦋1⦌) _⦋0⦌} {p p' q q' : Δ[1] ⟶ S _⦋0⦌}
    (hp : intervalVertex 0 ≫ p = SSet.const (edgeSource S a))
    (hq : intervalVertex 0 ≫ q = SSet.const (edgeTarget S a))
    (hp' : intervalVertex 0 ≫ p' = SSet.const (edgeSource S a'))
    (hq' : intervalVertex 0 ≫ q' = SSet.const (edgeTarget S a'))
    (ea : a = a') (ep : p = p') (eq : q = q') :
    edgeWithPaths a p q hp hq = edgeWithPaths a' p' q' hp' hq' := by
  subst ea ep eq
  rfl

/-- An arrow with constant paths gives the class of that arrow. -/
theorem edgeWithPaths_const (a : (S _⦋1⦌) _⦋0⦌) :
    edgeWithPaths a (SSet.const (edgeSource S a)) (SSet.const (edgeTarget S a))
      (SSet.comp_const _ _) (SSet.comp_const _ _) = HoArrow.ofEdge a := by
  rw [edgeWithPaths_eq _ (SSet.comp_const _ _) _ (SSet.comp_const _ _),
    mapSpace.yonedaEquiv_pathPoint_const S a rfl rfl]
  rfl

/-- The arrow of a path is the degenerate arrow at its start, with that path at the end. -/
theorem pathHoArrow_eq_edgeWithPaths (γ : Δ[1] ⟶ S _⦋0⦌) {x : (S _⦋0⦌) _⦋0⦌}
    (h : intervalVertex 0 ≫ γ = SSet.const x) :
    pathHoArrow S γ = edgeWithPaths ((S.σ 0).app (op ⦋0⦌) x) (SSet.const x) γ
      ((SSet.comp_const _ _).trans (congrArg SSet.const (mapSpace.edgeSource_σ S x).symm))
      (h.trans (congrArg SSet.const (mapSpace.edgeTarget_σ S x).symm)) := by
  obtain rfl : x = SSet.yonedaEquiv (intervalVertex 0 ≫ γ) := by
    rw [h, SSet.yonedaEquiv_const]
  exact (edgeWithPaths_eq _ (SSet.comp_const _ _) _ (eq_const_yonedaEquiv _)).symm

/-- A map takes an arrow with paths to the image arrow with the image paths. -/
theorem map_edgeWithPaths (φ : S ⟶ S') (a : (S _⦋1⦌) _⦋0⦌) (p q : Δ[1] ⟶ S _⦋0⦌)
    (hp : intervalVertex 0 ≫ p = SSet.const (edgeSource S a))
    (hq : intervalVertex 0 ≫ q = SSet.const (edgeTarget S a)) :
    (edgeWithPaths a p q hp hq).map φ =
      edgeWithPaths ((φ.app (op ⦋1⦌)).app (op ⦋0⦌) a) (p ≫ φ.app (op ⦋0⦌))
        (q ≫ φ.app (op ⦋0⦌))
        (by rw [edgeSource_map, ← Category.assoc, hp, SSet.const_comp])
        (by rw [edgeTarget_map, ← Category.assoc, hq, SSet.const_comp]) := by
  have h : ∀ r : Δ[1] ⟶ S _⦋0⦌, intervalVertex 1 ≫ r ≫ φ.app (op ⦋0⦌) = SSet.const
      ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) (SSet.yonedaEquiv (intervalVertex 1 ≫ r))) := fun r => by
    rw [← Category.assoc, eq_const_yonedaEquiv (intervalVertex 1 ≫ r), SSet.const_comp,
      SSet.yonedaEquiv_const]
  rw [edgeWithPaths_eq _ (h p) _ (h q)]
  refine congrArg (fun c : SSet.π₀ (mapSpace S' _ _) => (⟨_, _, c⟩ : HoArrow S')) ?_
  refine (SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk ?_)
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
  refine (hoPullback.mk_map _ _ _ _ _ _ _ _ _ _).trans
    (hoPullback.mk_congr _ _ (SSet.const_comp _ _) (Category.comp_id _) ?_)
  rw [pathSpace.ofHom_map]
  congr 1

/-- A map takes the arrow of a path to the arrow of the image path. -/
theorem map_pathHoArrow_eq (φ : S ⟶ S') (γ : Δ[1] ⟶ S _⦋0⦌) :
    (pathHoArrow S γ).map φ = pathHoArrow S' (γ ≫ φ.app (op ⦋0⦌)) := by
  have h : intervalVertex 0 ≫ γ = SSet.const _ := eq_const_yonedaEquiv _
  have h' : intervalVertex 0 ≫ γ ≫ φ.app (op ⦋0⦌) = SSet.const
      ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) (SSet.yonedaEquiv (intervalVertex 0 ≫ γ))) := by
    rw [← Category.assoc, h, SSet.const_comp, SSet.yonedaEquiv_const]
  rw [pathHoArrow_eq_edgeWithPaths γ h, map_edgeWithPaths, pathHoArrow_eq_edgeWithPaths _ h']
  refine edgeWithPaths_congr _ _ _ _ ?_ (SSet.const_comp _ _) rfl
  exact congrArg (fun f : S _⦋0⦌ ⟶ S' _⦋1⦌ =>
      f.app (op ⦋0⦌) (SSet.yonedaEquiv (intervalVertex 0 ≫ γ)))
    (φ.naturality (SimplexCategory.σ 0).op)

/-- A triangle with three paths exhibits one of its arrows with paths as a composite. -/
theorem isComposite_edgeWithPaths (t : (S _⦋2⦌) _⦋0⦌) {a b c : (S _⦋1⦌) _⦋0⦌}
    (p q r : Δ[1] ⟶ S _⦋0⦌) (hpa : intervalVertex 0 ≫ p = SSet.const (edgeSource S a))
    (hqa : intervalVertex 0 ≫ q = SSet.const (edgeTarget S a))
    (hqb : intervalVertex 0 ≫ q = SSet.const (edgeSource S b))
    (hrb : intervalVertex 0 ≫ r = SSet.const (edgeTarget S b))
    (hpc : intervalVertex 0 ≫ p = SSet.const (edgeSource S c))
    (hrc : intervalVertex 0 ≫ r = SSet.const (edgeTarget S c))
    (ha : (S.δ 2).app (op ⦋0⦌) t = a) (hb : (S.δ 0).app (op ⦋0⦌) t = b)
    (hc : (S.δ 1).app (op ⦋0⦌) t = c) :
    HoArrow.IsComposite (edgeWithPaths a p q hpa hqa) (edgeWithPaths b q r hqb hrb)
      (edgeWithPaths c p r hpc hrc) := by
  subst ha hb hc
  exact ⟨_, _, _, _, _, _, ⟨SSet.yonedaEquiv (compSpace.pathPoint S t p q r
      (hpa.trans (congrArg SSet.const (edgeSource_δ S t 2))) (eq_const_yonedaEquiv _)
      (hqa.trans (congrArg SSet.const (edgeTarget_δ S t 2))) (eq_const_yonedaEquiv _)
      (hrb.trans (congrArg SSet.const (edgeTarget_δ S t 0))) (eq_const_yonedaEquiv _)),
    congrArg SSet.π₀.mk ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
      (compSpace.pathPoint_first S _ _ _ _ _ _ _ _ _ _))),
    congrArg SSet.π₀.mk ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
      (compSpace.pathPoint_second S _ _ _ _ _ _ _ _ _ _))),
    congrArg SSet.π₀.mk ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
      (compSpace.pathPoint_composite S _ _ _ _ _ _ _ _ _ _)))⟩, rfl, rfl, rfl⟩

/-- A face of a degenerate triangle. -/
theorem δ_σ_of_eq (i : Fin 3) (j : Fin 2) {f : ⦋1⦌ ⟶ ⦋1⦌}
    (h : SimplexCategory.δ i ≫ SimplexCategory.σ j = f) (a : (S _⦋1⦌) _⦋0⦌) :
    (S.δ i).app (op ⦋0⦌) ((S.σ j).app (op ⦋0⦌) a) = (S.map f.op).app (op ⦋0⦌) a := by
  simp only [SimplicialObject.δ, SimplicialObject.σ, ← NatTrans.comp_app_apply,
    ← Functor.map_comp, ← op_comp, h]

/-- An arrow with paths keeps its class when the arrow and both paths move together and the far
ends of the paths stand still. -/
theorem edgeWithPaths_eq_of_family (η : Δ[1] ⟶ S _⦋1⦌) (P Q : Δ[1] ⊗ Δ[1] ⟶ S _⦋0⦌)
    {a₀ a₁ : (S _⦋1⦌) _⦋0⦌} {x y : (S _⦋0⦌) _⦋0⦌} {p₀ q₀ p₁ q₁ : Δ[1] ⟶ S _⦋0⦌}
    (hp₀ : intervalVertex 0 ≫ p₀ = SSet.const (edgeSource S a₀))
    (hq₀ : intervalVertex 0 ≫ q₀ = SSet.const (edgeTarget S a₀))
    (hp₁ : intervalVertex 0 ≫ p₁ = SSet.const (edgeSource S a₁))
    (hq₁ : intervalVertex 0 ≫ q₁ = SSet.const (edgeTarget S a₁))
    (ha₀ : intervalVertex 0 ≫ η = SSet.const a₀) (ha₁ : intervalVertex 1 ≫ η = SSet.const a₁)
    (hP : pathSpace.incl Δ[1] 0 ≫ P = η ≫ S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    (hQ : pathSpace.incl Δ[1] 0 ≫ Q = η ≫ S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
    (hP' : pathSpace.incl Δ[1] 1 ≫ P = SSet.const x)
    (hQ' : pathSpace.incl Δ[1] 1 ≫ Q = SSet.const y)
    (eP₀ : lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ P = p₀)
    (eQ₀ : lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ Q = q₀)
    (eP₁ : lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ P = p₁)
    (eQ₁ : lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ Q = q₁) :
    edgeWithPaths a₀ p₀ q₀ hp₀ hq₀ = edgeWithPaths a₁ p₁ q₁ hp₁ hq₁ := by
  let E : Δ[1] ⟶ mapSpace S x y :=
    hoPullback.mk η (SSet.stdSimplex.isTerminalObj₀.from Δ[1])
      (MonoidalClosed.curry (lift P Q))
      (by rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, comp_lift, comp_lift, hP, hQ])
      (by rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, comp_lift, comp_lift, hP', hQ',
        SSet.comp_const, SSet.comp_const])
  have key : ∀ (j : Fin 2) (R : Δ[1] ⊗ Δ[1] ⟶ S _⦋0⦌) (r : Δ[1] ⟶ S _⦋0⦌) (z : (S _⦋0⦌) _⦋0⦌),
      lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm j)) ≫ R = r →
      pathSpace.incl Δ[1] 1 ≫ R = SSet.const z → intervalVertex 1 ≫ r = SSet.const z := by
    intro j R r z e hR
    have hv : intervalVertex 1 ≫ lift (𝟙 Δ[1])
          (SSet.const (SSet.stdSimplex.obj₀Equiv.symm j)) =
        intervalVertex j ≫ pathSpace.incl Δ[1] 1 := by
      ext : 1 <;> simp [pathSpace.incl, intervalVertex, SSet.comp_const]
    rw [← e, ← Category.assoc, hv, Category.assoc, hR, SSet.comp_const]
  have end_ : ∀ (j : Fin 2) {a : (S _⦋1⦌) _⦋0⦌} {p q : Δ[1] ⟶ S _⦋0⦌}
      (hp : intervalVertex 0 ≫ p = SSet.const (edgeSource S a))
      (hq : intervalVertex 0 ≫ q = SSet.const (edgeTarget S a))
      (hx : intervalVertex 1 ≫ p = SSet.const x) (hy : intervalVertex 1 ≫ q = SSet.const y),
      intervalVertex j ≫ η = SSet.const a →
      lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm j)) ≫ P = p →
      lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm j)) ≫ Q = q →
      intervalVertex j ≫ E = mapSpace.pathPoint S a p q hp hx hq hy := by
    intro j a p q hp hq hx hy hη eP eQ
    refine (hoPullback.comp_mk _ _ _ _ _ _).trans (hoPullback.mk_congr _ _ hη
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_)
    rw [← MonoidalClosed.curry_natural_left, pathSpace.ofHom, whiskerLeft_intervalVertex,
      Category.assoc, comp_lift (lift _ _), eP, eQ]
  rw [edgeWithPaths_eq hp₀ (key 0 P p₀ x eP₀ hP') hq₀ (key 0 Q q₀ y eQ₀ hQ'),
    edgeWithPaths_eq hp₁ (key 1 P p₁ x eP₁ hP') hq₁ (key 1 Q q₁ y eQ₁ hQ')]
  refine congrArg (fun c : SSet.π₀ (mapSpace S x y) => (⟨x, y, c⟩ : HoArrow S)) ?_
  exact SSet.π₀.sound (edgeOfEndpoints E (end_ 0 _ _ _ _ ha₀ eP₀ eQ₀)
    (end_ 1 _ _ _ _ ha₁ eP₁ eQ₁))

/-- An arrow moving in a family, followed by the arrow of the path of its targets, has the same
composite as the arrow of the path of its sources followed by the arrow it moves to. -/
theorem exists_isComposite_moving (η : Δ[1] ⟶ S _⦋1⦌) {e₀ e₁ : (S _⦋1⦌) _⦋0⦌}
    (h₀ : intervalVertex 0 ≫ η = SSet.const e₀) (h₁ : intervalVertex 1 ≫ η = SSet.const e₁) :
    ∃ w, HoArrow.IsComposite (HoArrow.ofEdge e₀)
        (pathHoArrow S (η ≫ S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)) w ∧
      HoArrow.IsComposite (pathHoArrow S (η ≫ S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op))
        (HoArrow.ofEdge e₁) w := by
  let ρ : Fin 2 → (Δ[1] ⟶ S _⦋0⦌) := fun j => η ≫ S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op
  have hρ : ∀ {i : Fin 2} {e : (S _⦋1⦌) _⦋0⦌}, intervalVertex i ≫ η = SSet.const e → ∀ j,
      intervalVertex i ≫ ρ j =
        SSet.const ((S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋0⦌) e) :=
    fun h j => by rw [← Category.assoc, h, SSet.const_comp]
  have hs : intervalVertex 0 ≫ ρ 0 = SSet.const (edgeSource S e₀) := hρ h₀ 0
  have ht : intervalVertex 0 ≫ ρ 1 = SSet.const (edgeTarget S e₀) := hρ h₀ 1
  have degen : ∀ (i : Fin 3) (j v : Fin 2),
      SimplexCategory.δ i ≫ SimplexCategory.σ j =
        SimplexCategory.σ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ v →
      (S.δ i).app (op ⦋0⦌) ((S.σ j).app (op ⦋0⦌) e₀) = (S.σ 0).app (op ⦋0⦌)
        ((S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app (op ⦋0⦌) e₀) := fun i j v h => by
    rw [δ_σ_of_eq i j h, op_comp, S.map_comp]
    rfl
  have whole : ∀ (i : Fin 3) (j : Fin 2),
      SimplexCategory.δ i ≫ SimplexCategory.σ j = 𝟙 ⦋1⦌ →
      (S.δ i).app (op ⦋0⦌) ((S.σ j).app (op ⦋0⦌) e₀) = e₀ := fun i j h => by
    rw [δ_σ_of_eq i j h, op_id, S.map_id]
    rfl
  have slide : edgeWithPaths e₀ (ρ 0) (ρ 1) hs ht = HoArrow.ofEdge e₁ := by
    rw [← edgeWithPaths_const e₁]
    refine edgeWithPaths_eq_of_family η (intervalMax ≫ ρ 0) (intervalMax ≫ ρ 1)
      (x := edgeSource S e₁) (y := edgeTarget S e₁) _ _ _ _ h₀ h₁ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals first
      | rw [pathSpace.incl, reassoc_of% lift_const_zero_id_intervalMax]
      | rw [pathSpace.incl, reassoc_of% lift_const_one_id_intervalMax]
      | rw [reassoc_of% lift_id_const_zero_intervalMax]
      | rw [reassoc_of% lift_id_const_one_intervalMax]
    all_goals
      rw [← SSet.comp_const (SSet.stdSimplex.isTerminalObj₀.from Δ[1])
        (SSet.stdSimplex.obj₀Equiv.symm 1), Category.assoc]
      exact (congrArg (_ ≫ ·) (hρ h₁ _)).trans (SSet.comp_const _ _)
  have cs : intervalVertex 0 ≫ (SSet.const (edgeSource S e₀) : Δ[1] ⟶ S _⦋0⦌) =
      SSet.const (edgeSource S e₀) := SSet.comp_const _ _
  refine ⟨edgeWithPaths e₀ (SSet.const (edgeSource S e₀)) (ρ 1) cs ht, ?_, ?_⟩
  · rw [pathHoArrow_eq_edgeWithPaths _ ht, ← edgeWithPaths_const e₀]
    exact isComposite_edgeWithPaths ((S.σ 1).app (op ⦋0⦌) e₀) _ _ _ _ _ _ _ _ _
      (whole 2 1 (SimplexCategory.δ_comp_σ_succ (i := (1 : Fin 2))))
      (degen 0 1 1 (by ext i; fin_cases i <;> rfl))
      (whole 1 1 (SimplexCategory.δ_comp_σ_self (i := (1 : Fin 2))))
  · rw [pathHoArrow_eq_edgeWithPaths _ hs, ← slide]
    exact isComposite_edgeWithPaths ((S.σ 0).app (op ⦋0⦌) e₀) _ _ _ _ _ _ _ _ _
      (degen 2 0 0 (by ext i; fin_cases i <;> rfl))
      (whole 0 0 (SimplexCategory.δ_comp_σ_self (i := (0 : Fin 2))))
      (whole 1 0 (SimplexCategory.δ_comp_σ_succ (i := (0 : Fin 2))))

/-- Two sides of a square of objects from its first corner have the diagonal as composite. -/
theorem isComposite_sides (H : Δ[1] ⊗ Δ[1] ⟶ S _⦋0⦌) :
    HoArrow.IsComposite
      (pathHoArrow S (lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ H))
      (pathHoArrow S (pathSpace.incl Δ[1] 1 ≫ H))
      (pathHoArrow S (lift (𝟙 Δ[1]) (𝟙 Δ[1]) ≫ H)) := by
  let A : Δ[1] ⟶ S _⦋0⦌ := lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ H
  let B : Δ[1] ⟶ S _⦋0⦌ := pathSpace.incl Δ[1] 1 ≫ H
  let D : Δ[1] ⟶ S _⦋0⦌ := lift (𝟙 Δ[1]) (𝟙 Δ[1]) ≫ H
  let x := SSet.yonedaEquiv (intervalVertex 0 ≫ A)
  let y := SSet.yonedaEquiv (intervalVertex 1 ≫ A)
  have hA : intervalVertex 0 ≫ A = SSet.const x := eq_const_yonedaEquiv _
  have hA₁ : intervalVertex 1 ≫ A = SSet.const y := eq_const_yonedaEquiv _
  have eD : intervalVertex 0 ≫ lift (𝟙 Δ[1]) (𝟙 Δ[1]) = intervalVertex 0 ≫
      lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) := by
    rw [comp_lift, comp_lift, Category.comp_id, SSet.comp_const]
  have eB : intervalVertex 0 ≫ pathSpace.incl Δ[1] 1 = intervalVertex 1 ≫
      lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) := by
    rw [pathSpace.incl, comp_lift, comp_lift, Category.comp_id, Category.comp_id, SSet.comp_const,
      SSet.comp_const]
  have hD : intervalVertex 0 ≫ D = SSet.const x :=
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ H) eD).trans (Category.assoc _ _ _))).trans
      hA
  have hB : intervalVertex 0 ≫ B = SSet.const y :=
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ H) eB).trans (Category.assoc _ _ _))).trans
      hA₁
  rw [pathHoArrow_eq_edgeWithPaths _ hA, pathHoArrow_eq_edgeWithPaths _ hB,
    pathHoArrow_eq_edgeWithPaths _ hD]
  let σx := (S.σ 0).app (op ⦋0⦌) x
  have hA' : intervalVertex 0 ≫ A = SSet.const (edgeSource S σx) :=
    hA.trans (congrArg SSet.const (mapSpace.edgeSource_σ S x).symm)
  have hD' : intervalVertex 0 ≫ D = SSet.const (edgeTarget S σx) :=
    hD.trans (congrArg SSet.const (mapSpace.edgeTarget_σ S x).symm)
  have slide : edgeWithPaths σx A D hA' hD' = edgeWithPaths ((S.σ 0).app (op ⦋0⦌) y)
      (SSet.const y) B ((SSet.comp_const _ _).trans
        (congrArg SSet.const (mapSpace.edgeSource_σ S y).symm))
      (hB.trans (congrArg SSet.const (mapSpace.edgeTarget_σ S y).symm)) := by
    let c := SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)
    refine edgeWithPaths_eq_of_family (A ≫ S.σ 0) (intervalMax ≫ A)
      (lift intervalMax (fst _ _) ≫ H) (x := y)
      (y := SSet.yonedaEquiv (lift (SSet.const c) (SSet.const c) ≫ H)) _ _ _ _
      (by rw [← Category.assoc, hA, SSet.const_comp])
      (by rw [← Category.assoc, hA₁, SSet.const_comp]) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [pathSpace.incl, reassoc_of% lift_const_zero_id_intervalMax, Category.assoc,
        σ_comp_map_const, Category.comp_id]
    · rw [pathSpace.incl, ← Category.assoc, comp_lift, lift_const_zero_id_intervalMax, lift_fst,
        Category.assoc, σ_comp_map_const, Category.comp_id]
    · rw [pathSpace.incl, reassoc_of% lift_const_one_id_intervalMax,
        ← SSet.comp_const (SSet.stdSimplex.isTerminalObj₀.from Δ[1]) c, Category.assoc]
      exact (congrArg (_ ≫ ·) hA₁).trans (SSet.comp_const _ _)
    · have hc : (lift (SSet.const c) (SSet.const c) : Δ[1] ⟶ Δ[1] ⊗ Δ[1]) =
          SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫ lift (SSet.const c) (SSet.const c) := by
        rw [comp_lift, SSet.comp_const]
      rw [pathSpace.incl, ← Category.assoc, comp_lift, lift_const_one_id_intervalMax, lift_fst,
        hc, Category.assoc]
      exact (congrArg (_ ≫ ·) (eq_const_yonedaEquiv _)).trans (SSet.comp_const _ _)
    · rw [reassoc_of% lift_id_const_zero_intervalMax]
    · rw [← Category.assoc, comp_lift, lift_id_const_zero_intervalMax, lift_fst]
    · rw [reassoc_of% lift_id_const_one_intervalMax,
        ← SSet.comp_const (SSet.stdSimplex.isTerminalObj₀.from Δ[1]) c, Category.assoc]
      exact (congrArg (_ ≫ ·) hA₁).trans (SSet.comp_const _ _)
    · rw [← Category.assoc, comp_lift, lift_id_const_one_intervalMax, lift_fst]
      rfl
  rw [← slide]
  exact isComposite_edgeWithPaths ((S.σ 0).app (op ⦋0⦌) σx) _ _ _ _ _ _ _ _ _
    (δ_σ_σ x 2) (δ_σ_σ x 0) (δ_σ_σ x 1)

/-- The two ways around a square of objects have one composite. -/
theorem exists_isComposite_square (H : Δ[1] ⊗ Δ[1] ⟶ S _⦋0⦌) :
    ∃ w, HoArrow.IsComposite
        (pathHoArrow S (lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ H))
        (pathHoArrow S (pathSpace.incl Δ[1] 1 ≫ H)) w ∧
      HoArrow.IsComposite (pathHoArrow S (pathSpace.incl Δ[1] 0 ≫ H))
        (pathHoArrow S
          (lift (𝟙 Δ[1]) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ H)) w := by
  refine ⟨_, isComposite_sides H, ?_⟩
  have h := isComposite_sides (lift (snd Δ[1] Δ[1]) (fst _ _) ≫ H)
  simp only [pathSpace.incl, ← Category.assoc, comp_lift, lift_fst, lift_snd] at h
  exact h

end CobordismProgram
