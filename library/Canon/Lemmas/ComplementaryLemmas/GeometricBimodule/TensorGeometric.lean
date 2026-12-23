import Canon.Lemmas.ComplementaryLemmas.GeometricBimodule.Compose
import Canon.Lemmas.ComplementaryLemmas.GeometricBimodule.Crossingless

/-!
# The tensor product of geometric bimodules

The tensor product commutes with direct sums and shifts, and the tensor product of the bimodules of
two flat tangles is that of a stacked code without crossings.  So the tensor product of two
geometric bimodules is geometric.
-/

open CategoryTheory Limits Khovanov

noncomputable section

namespace ComplementaryLemmas.GeometricBimodule

variable {k m n : ℕ}

/-- The tensor product, as a bifunctor. -/
def tensorBifunctor (k m n : ℕ) : ArcBimodule k m ⥤ ArcBimodule m n ⥤ ArcBimodule k n where
  obj M :=
    { obj := tensor M
      map := tensorMap (𝟙 M)
      map_id := fun _ => tensorMap_id
      map_comp := fun _ _ => tensor_hom_ext fun _ _ => rfl }
  map f :=
    { app := fun N => tensorMap f (𝟙 N)
      naturality := fun _ _ _ => tensor_hom_ext fun _ _ => rfl }
  map_id _ := NatTrans.ext (funext fun _ => tensorMap_id)
  map_comp _ _ := NatTrans.ext (funext fun _ => tensor_hom_ext fun _ _ => rfl)

/-- The tensor product is additive in its second factor. -/
instance (M : ArcBimodule k m) : ((tensorBifunctor k m n).obj M).Additive where
  map_add {_ _ f g} := tensor_hom_ext fun v w => map_add (tmul M _ v) (f.1 w) (g.1 w)

/-- The tensor product is additive in its first factor. -/
instance (N : ArcBimodule m n) : ((tensorBifunctor k m n).flip.obj N).Additive where
  map_add {_ M' f g} := tensor_hom_ext fun v w =>
    LinearMap.congr_fun (map_add (tmul M' N) (f.1 v) (g.1 v)) w

/-- An additive functor commutes with direct sums. -/
def mapProdIso {m' n' : ℕ} (F : ArcBimodule m n ⥤ ArcBimodule m' n') [F.Additive]
    (M M' : ArcBimodule m n) : F.obj (M.prod M') ≅ (F.obj M).prod (F.obj M') :=
  have := preservesBinaryBiproducts_of_preservesBiproducts F
  F.mapIso (biprod.uniqueUpToIso M M' (ArcBimodule.prodBiconeIsBilimit M M')) ≪≫
    F.mapBiprod M M' ≪≫ (biprod.uniqueUpToIso _ _ (ArcBimodule.prodBiconeIsBilimit _ _)).symm

/-- An additive functor takes the zero bimodule to the zero bimodule. -/
def mapZeroIso {m' n' : ℕ} (F : ArcBimodule m n ⥤ ArcBimodule m' n') [F.Additive] :
    F.obj (ArcBimodule.zero m n) ≅ ArcBimodule.zero m' n' :=
  (F.map_isZero ((IsZero.iff_id_eq_zero _).2
    (Subtype.ext (LinearMap.ext fun _ => Subsingleton.elim _ _)))).iso
      ((IsZero.iff_id_eq_zero _).2 (Subtype.ext (LinearMap.ext fun _ => Subsingleton.elim _ _)))

/-- The shifts of the factors add up. -/
def tensorShiftIso (M : ArcBimodule k m) (N : ArcBimodule m n) (s t : ℤ) :
    tensor ((ArcBimodule.shift s).obj M) ((ArcBimodule.shift t).obj N) ≅
      (ArcBimodule.shift (s + t)).obj (tensor M N) :=
  isoOfBijective (tensorLift (P := (ArcBimodule.shift (s + t)).obj (tensor M N)) (tmul M N)
    (fun v x w => tmul_act v x w) (fun _ _ _ => rfl) (fun _ _ _ => rfl) fun a b v hv w hw => by
      show tmul M N v w ∈ (tensor M N).grading (a + b - (s + t))
      rw [add_sub_add_comm]
      exact tmul_mem hv hw)
    ((funext (tensor_congr (M := M) (N := N) (f := LinearMap.id)
      (g := balancedLift (tmul M N) fun v x w => tmul_act v x w) fun _ _ => rfl) : id = _) ▸
        Function.bijective_id)

/-- The tensor product of the bimodules of two flat tangles is geometric. -/
theorem isGeometric_tensor_flat (T : FlatTangle k m) (T' : FlatTangle m n) :
    (tensor (flat T) (flat T')).IsGeometric := by
  obtain ⟨κ, h⟩ := exists_isCode T
  obtain ⟨κ', h'⟩ := exists_isCode T'
  let s : (crossinglessCode κ T.numCircles).State := fun k => k.elim0
  let s' : (crossinglessCode κ' T'.numCircles).State := fun k => k.elim0
  exact isGeometric_of_iso ((composeIso (s₂ := s) (s₁ := s') rfl).symm ≪≫
    tensorIso (flatIso h) (flatIso h')) (isGeometric_codeBimodule rfl _)

/-- **The tensor product of two geometric bimodules is geometric.** -/
theorem isGeometric_tensor {M : ArcBimodule k m} {N : ArcBimodule m n} (hM : M.IsGeometric)
    (hN : N.IsGeometric) : (tensor M N).IsGeometric := by
  refine isGeometric_induction (P := fun M => (tensor M N).IsGeometric)
    (fun e h => isGeometric_of_iso (((tensorBifunctor k m n).flip.obj N).mapIso e) h)
    (isGeometric_of_iso (mapZeroIso ((tensorBifunctor k m n).flip.obj N)).symm isGeometric_zero)
    (fun h h' => isGeometric_of_iso (mapProdIso ((tensorBifunctor k m n).flip.obj N) _ _).symm
      (isGeometric_prod h h')) (fun T s => ?_) hM
  refine isGeometric_induction
    (P := fun N => (tensor ((ArcBimodule.shift s).obj (flat T)) N).IsGeometric)
    (fun e h => isGeometric_of_iso (((tensorBifunctor k m n).obj _).mapIso e) h)
    (isGeometric_of_iso (mapZeroIso ((tensorBifunctor k m n).obj _)).symm isGeometric_zero)
    (fun h h' => isGeometric_of_iso (mapProdIso ((tensorBifunctor k m n).obj _) _ _).symm
      (isGeometric_prod h h')) (fun T' t => ?_) hN
  exact isGeometric_of_iso (tensorShiftIso _ _ s t).symm
    (isGeometric_shift _ (isGeometric_tensor_flat T T'))

end ComplementaryLemmas.GeometricBimodule
