import Canon.Lemmas.ComplementaryLemmas.HomotopyLimit.Initial
import Canon.Lemmas.InfinityCat.CompositeTrivialFibration
import Canon.Lemmas.InfinityCat.LeftFibrationInvertible
import Canon.Lemmas.InfinityCat.PathFibreProduct.Invariance

/-!
# Homotopy limits and trivial fibrations

A natural transformation of diagrams of quasicategories whose components are trivial fibrations
gives a trivial fibration of homotopy limits.  The homotopy limit of contractible Kan complexes is
a contractible Kan complex.

## Main results

* `ComplementaryLemmas.HomotopyLimit.map`: the map of homotopy limits of a natural transformation.
* `ComplementaryLemmas.HomotopyLimit.trivialFibrations_map`: its lifting property.
* `ComplementaryLemmas.HomotopyLimit.trivialFibrations_toUnit`: the case of contractible Kan complexes.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat InfinityCat.Monadicity
open Export (relativeNerve)

noncomputable section

namespace ComplementaryLemmas.HomotopyLimit

variable {J : Type u} [SmallCategory J] {D D' : J ⥤ SSet.{u}} {K L : SSet.{u}}

/-- The map of relative nerves of a natural transformation whose components are trivial fibrations
is a trivial fibration. -/
theorem trivialFibrations_nerveMapNat (t : D ⟶ D') (ht : ∀ j, trivialFibrations (t.app j)) :
    trivialFibrations (nerveMapNat t) := by
  rw [trivialFibrations, rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {σ τ} sq => ?_⟩
  obtain ⟨l, hl, hl'⟩ := exists_lift_of_components t last_mem_of_notMem_boundary σ τ sq.w
    fun s b _ _ _ hsb => exists_lift_of_rlp_mono (ht _) _ s b hsb
  exact ⟨⟨⟨l, hl, hl'⟩⟩⟩

/-- The family of the values of a natural transformation on a family. -/
def mapFamily (t : D ⟶ D') {b : K ⟶ nerve J} (φ : Family b D) : Family b D' where
  val k a := (t.app _).app (op k) (φ.val k a)
  compat {k l} ψ a := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (t.naturality (lastTransition b ψ a)) (op l)) (φ.val l (K.map ψ.op a))).symm.trans ?_
    refine (congrArg ((t.app _).app (op l)) (φ.compat ψ a)).trans ?_
    exact NatTrans.naturality_apply (t.app _) ψ.op (φ.val k a)

/-- The maps of the family of the values of a natural transformation. -/
theorem component_mapFamily (t : D ⟶ D') (φ : Family (fst (nerve J) K) D) (x : J) :
    component (mapFamily t φ) x = component φ x ≫ t.app x := by
  ext n a
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app
    (t.naturality (a.1.obj (Fin.last n.unop.len)).hom) n) (φ.val n.unop (under a))).symm

/-- The family of a restricted map. -/
theorem ofEnd_comp (j : K ⟶ L) (f : L ⟶ end_ (bkDiagram D)) (k : SimplexCategory)
    (a : (nerve J ⊗ K).obj (op k)) :
    (ofEnd (j ≫ f)).val k a = (ofEnd f).val k ((nerve J ◁ j).app (op k) a) := by
  have h (x : J) : MonoidalClosed.uncurry ((j ≫ f) ≫ proj D x) =
      nerve (Over x) ◁ j ≫ MonoidalClosed.uncurry (f ≫ proj D x) := by
    rw [Category.assoc, MonoidalClosed.uncurry_natural_left]
  exact congrArg (fun g : nerve (Over _) ⊗ K ⟶ D.obj _ => g.app (op k) (overLast a.1, a.2)) (h _)

/-- The values of a family on a restricted parameter. -/
theorem restrict_val {j : K ⟶ L} (φ : Family (fst (nerve J) L) D)
    (h : (nerve J ◁ j ≫ φ.toHom) ≫ Export.relativeNerve.proj D = fst (nerve J) K)
    (k : SimplexCategory) (a : (nerve J ⊗ K).obj (op k)) :
    (Family.ofHom (nerve J ◁ j ≫ φ.toHom) h).val k a =
      φ.val k ((nerve J ◁ j).app (op k) a) :=
  congrArg (fun φ : Family (fst (nerve J) L) D => φ.val k ((nerve J ◁ j).app (op k) a))
    φ.ofHom_toHom

/-- The map of Bousfield-Kan ends that a natural transformation gives. -/
def endMap (t : D ⟶ D') : end_ (bkDiagram D) ⟶ end_ (bkDiagram D') :=
  toEnd (mapFamily t (ofEnd (𝟙 _)))

/-- The map of Bousfield-Kan ends, by families. -/
theorem comp_endMap (t : D ⟶ D') (f : K ⟶ end_ (bkDiagram D)) :
    f ≫ endMap t = toEnd (mapFamily t (ofEnd f)) :=
  comp_toEnd f _ _ fun k a => congrArg ((t.app _).app (op k))
    ((congrArg (fun g : K ⟶ end_ (bkDiagram D) => (ofEnd g).val k a)
      (Category.comp_id f).symm).trans (ofEnd_comp f (𝟙 _) k a))

/-- The components of the map of Bousfield-Kan ends. -/
theorem endMap_proj (t : D ⟶ D') (x : J) :
    endMap t ≫ proj D' x = proj D x ≫ (ihom (nerve (Over x))).map (t.app x) := by
  rw [endMap, toEnd_proj, component_mapFamily, component_ofEnd, Category.id_comp,
    MonoidalClosed.curry_natural_right, MonoidalClosed.curry_uncurry]

/-- The map of Bousfield-Kan ends restricts to the homotopy limits. -/
theorem range_incl_comp_endMap_le (t : D ⟶ D') :
    Subcomplex.range (incl D ≫ endMap t) ≤ homotopyLimitSubcomplex D' := by
  rw [range_le_homotopyLimitSubcomplex_iff, comp_endMap, ofEnd_toEnd]
  exact fun e k => LocalizationExistence.isInvertibleEdge_app (t.app _)
    ((range_le_homotopyLimitSubcomplex_iff (incl D)).1
      (by simpa using range_comp_incl_le (𝟙 (homotopyLimit D))) e k)

/-- **The map of homotopy limits** that a natural transformation gives. -/
def map (t : D ⟶ D') : homotopyLimit D ⟶ homotopyLimit D' :=
  Subcomplex.lift (incl D ≫ endMap t) (range_incl_comp_endMap_le t)

/-- The map of homotopy limits is the restriction of the map of Bousfield-Kan ends. -/
theorem map_incl (t : D ⟶ D') : map t ≫ incl D' = incl D ≫ endMap t :=
  Subcomplex.lift_ι _ _

/-- **Homotopy limits preserve trivial fibrations** of diagrams of quasicategories. -/
theorem trivialFibrations_map (t : D ⟶ D') (hD' : ∀ j, Quasicategory (D'.obj j))
    (ht : ∀ j, trivialFibrations (t.app j)) : trivialFibrations (map t) := by
  intro K L j hj
  have : Mono j := hj
  constructor
  intro k b w
  let φ := ofEnd (k ≫ incl D)
  let ψ := ofEnd (b ≫ incl D')
  have hφψ (n : SimplexCategory) (a : (nerve J ⊗ K).obj (op n)) :
      (t.app _).app (op n) (φ.val n a) = ψ.val n ((nerve J ◁ j).app (op n) a) := by
    have h : toEnd (mapFamily t φ) = j ≫ b ≫ incl D' := by
      rw [← comp_endMap, Category.assoc, ← map_incl, ← Category.assoc, w.w, Category.assoc]
    refine Eq.trans ?_ (ofEnd_comp j (b ≫ incl D') n a)
    rw [← h, ofEnd_toEnd]
    rfl
  have : Mono (nerve J ◁ j) := (NatTrans.mono_iff_mono_app _).2 fun n =>
    (mono_iff_injective _).2 fun x y h => Prod.ext (congrArg Prod.fst h :)
      ((mono_iff_injective (j.app n)).1 inferInstance (congrArg Prod.snd h :))
  have hψ : (nerve J ◁ j ≫ ψ.toHom) ≫ Export.relativeNerve.proj D' = fst (nerve J) K := by
    rw [Category.assoc, Family.toHom_proj, whiskerLeft_fst]
  obtain ⟨l, hl, hlt⟩ := exists_lift_of_rlp_mono (trivialFibrations_nerveMapNat t ht) (nerve J ◁ j)
    φ.toHom ψ.toHom (Monadicity.hom_ext (by rw [Category.assoc, nerveMapNat_proj,
      Family.toHom_proj]) hψ fun n a => by
      refine (Family.ofHom_nerveMapNat t φ.toHom φ.toHom_proj n a).trans ?_
      rw [Family.ofHom_toHom]
      exact (hφψ n a).trans (restrict_val ψ hψ n a).symm)
  have hlp : l ≫ Export.relativeNerve.proj D = fst (nerve J) L := by
    rw [← nerveMapNat_proj t, ← Category.assoc, hlt, Family.toHom_proj]
  let θ : Family (fst (nerve J) L) D := Family.ofHom l hlp
  have hθ : mapFamily t θ = ψ := Family.ext (funext fun n => funext fun a => by
    exact (Family.ofHom_nerveMapNat t l hlp n a).symm.trans
      (congrArg (fun φ : Family (fst (nerve J) L) D' => φ.val n a) (ofHom_eq _ hlt)))
  have hφ (n : SimplexCategory) (a : (nerve J ⊗ K).obj (op n)) :
      φ.val n a = θ.val n ((nerve J ◁ j).app (op n) a) :=
    congrArg (fun φ : Family (fst (nerve J) K) D => φ.val n a)
      (ofHom_eq (by rw [hl, Family.toHom_proj]) hl).symm
  obtain ⟨c, hc⟩ := exists_comp_incl_eq (toEnd θ) ((range_le_homotopyLimitSubcomplex_iff _).2
    fun e a => by
      rw [ofEnd_toEnd]
      have := hD' (lastObj (fst (nerve J) L) (e, L.σ 0 a))
      refine leftFibrations.isInvertibleEdge_of_map (leftFibrations.of_rlp_monomorphisms (ht _)) ?_
      have h : (D'.obj _).IsInvertibleEdge (ψ.val ⦋1⦌ (e, L.σ 0 a)) :=
        (range_le_homotopyLimitSubcomplex_iff _).1 (range_comp_incl_le b) e a
      rwa [← hθ] at h)
  refine ⟨⟨c, ?_, ?_⟩⟩
  · rw [← cancel_mono (incl D), Category.assoc, hc, comp_toEnd j θ φ hφ, toEnd_ofEnd]
  · rw [← cancel_mono (incl D'), Category.assoc, map_incl, ← Category.assoc, hc, comp_endMap,
      ofEnd_toEnd, hθ, toEnd_ofEnd]

/-- Maps to the homotopy limit of points are equal. -/
theorem hom_const_unit_eq (f g : K ⟶ homotopyLimit ((Functor.const J).obj (𝟙_ SSet.{u}))) :
    f = g := by
  refine (cancel_mono (incl _)).1 (end_.hom_ext fun x => ?_)
  exact MonoidalClosed.uncurry_injective (toUnit_unique _ _)

/-- **The homotopy limit of contractible Kan complexes** is a contractible Kan complex. -/
theorem trivialFibrations_toUnit (hD : ∀ j, trivialFibrations (toUnit (D.obj j))) :
    trivialFibrations (toUnit (homotopyLimit D)) := by
  let t : D ⟶ (Functor.const J).obj (𝟙_ SSet.{u}) := { app j := toUnit (D.obj j) }
  obtain ⟨c, -⟩ := exists_comparison (D := (Functor.const J).obj (𝟙_ SSet.{u}))
    (fun _ => 𝟙 (𝟙_ SSet.{u})) fun _ => rfl
  have hu : Quasicategory (𝟙_ SSet.{u}) :=
    (quasicategory_iff_of_isTerminal (𝟙 _) isTerminalTensorUnit).2 ⟨innerFibrations.id_mem _⟩
  intro K L i hi
  constructor
  intro k b w
  have := trivialFibrations_map t (fun _ => hu) hD i hi
  have sq : CommSq k i (map t) (b ≫ c) := ⟨hom_const_unit_eq _ _⟩
  exact ⟨⟨⟨sq.lift, sq.fac_left, toUnit_unique _ _⟩⟩⟩

/-- The homotopy limit of contractible Kan complexes has a vertex. -/
theorem nonempty_vertex (hD : ∀ j, trivialFibrations (toUnit (D.obj j))) :
    Nonempty ((homotopyLimit D) _⦋0⦌) :=
  let ⟨x, _⟩ := exists_vertex_app_eq_of_rlp (trivialFibrations_toUnit hD) PUnit.unit
  ⟨x⟩

end ComplementaryLemmas.HomotopyLimit
